"""The second emitter: a C function as a definition over the shared model of memory.

`lift.py` writes a function over CInt, a Nat below 2^N, which the prover can decide on but which
has no memory. This emitter writes the same function over the model the lifter of compiled code
uses (Hologram-Technologies/holo-linux, modelled-lift/prelude.lex), so one model serves both lanes:

- a value is a UInt64 holding its bits, zero above its width;
- memory is one map from address to byte, read and written by kLoad1/2/4/8 and kStore1/2/4/8;
- a function is `memory, callbacks, fuel, r0..` to `(Option Ran)`; none means no claim.

What C leaves undefined gives none, never a guess: a read of a byte the map does not hold, a
division by zero, a shift by the width or more.

The prelude is not copied into this repository. The text written here names its definitions; the
caller pastes the prelude in front, as the other lane does.
"""
from __future__ import annotations

import re

NONE = "(ctor Option.none [Ran])"
TRAPPED = "(ctor Option.some [Ran] (ctor Ran.trapped))"
IMPORTS = "(Map UInt64 (Fn ((Map UInt64 UInt8)) (Fn (UInt64) (Fn (UInt64) (Fn (UInt64) (Fn (UInt64) (Fn (UInt64) (Fn (UInt64) (Option Ran)))))))))"
DATA_BASE, DATA_LIMIT = 0x100000000000, 4096       # the other lane's: constant data at addresses made up per unit
STACK_BASE, STACK_LIMIT = 0x200000000000, 4096   # the other lane's: frames at addresses made up per unit, never the same twice
FRAMED = {}       # definition name -> True when it keeps objects in a frame: a callee could write there unseen by a recording
GLOBALS = {}      # definition name -> [(parameter, symbol, internal, bytes, writable)]: each global it names, by address
INLINE = {"__builtin_expect", "__builtin_constant_p"}   # builtins the model computes in place, never a boundary
INDIRECT = {}     # definition name -> True when it calls through a pointer (a stand-in taken to write nothing)
LOOPS = {}        # definition name -> how many loop definitions it carries
BOUNDARIES = {}   # definition name -> [(symbol, argument count, variadic)]: the calls it makes, each answered by the imports map


def import_id(symbol):
    """The key of a callee in the imports map: the first 8 bytes of sha256(symbol), little-endian, as the other lane keys it."""
    import hashlib
    return int.from_bytes(hashlib.sha256(symbol.encode()).digest()[:8], "little")
WORD = "(ctor Option.none [UInt64])"
LIMIT = 400_000   # characters of one function's body; an if that does not return doubles what follows it


class Refuse(Exception):
    """cause is one of the register's words, so a refusal here and a cause there are the same thing."""

    def __init__(self, cause, detail=""):
        super().__init__(cause + (": " + detail if detail else ""))
        self.cause, self.detail = cause, detail


class T:
    def __init__(self, kind, bits=64, signed=False, to=None, name=None, count=None):
        self.kind, self.bits, self.signed, self.to, self.name, self.count = kind, bits, signed, to, name, count

    @property
    def mask(self):
        return (1 << self.bits) - 1

    @property
    def sign(self):
        return 1 << (self.bits - 1)


WORD64 = T("int", 64, False)


def lit(v):
    return f"({v} : UInt64)"


def cut(term, bits):
    return term if bits >= 64 else f"(prim bit_and {term} {lit((1 << bits) - 1)} : UInt64)"


def render(wrappers, body, none):
    """The wrappers opened around body, the first outermost."""
    for w in reversed(wrappers):
        if w[0] == "let":
            body = f"(let {w[1]} : UInt64 := {w[2]}; {body})"
        elif w[0] == "some":
            body = f"(match {w[2]} | Option.none => {none} | Option.some {w[1]} => {body})"
        elif w[0] == "memory":
            body = f"(match {w[2]} | Option.none => {none} | Option.some {w[1]} => {body})"
        elif w[0] == "call":
            _, ran, memory, whole, term = w
            body = f"(match {term} | Option.none => {none} | Option.some {ran} => (match {ran} | Ran.trapped => {TRAPPED} | Ran.returned {memory} {whole} => {body}))"
        else:
            body = f"(if {w[1]} then {body} else {none})"
    return body


class Unit:
    """What a function's body needs from its translation unit."""

    def __init__(self, types, layouts, enums=None, constants=None):
        self.types, self.layouts, self.absent = types, layouts, set()
        self.next_stack = STACK_BASE   # + (unit << 26) when a module holds several units: see at()
        self.next_data, self.globals = DATA_BASE, {}   # globals: name -> its declaration (the defining one when there is one)
        self.enums, self.constants = ({} if enums is None else enums), ({} if constants is None else constants)

    def at(self, unit):
        """Place this unit's frames in the stretch the other lane gives unit number `unit`."""
        self.next_stack = STACK_BASE + (unit << 26)
        self.next_data = DATA_BASE + (unit << 26)
        return self

    def constant(self, size):
        """A place for constant data, as the other lane's Space.constant makes one: 16-aligned, never the same twice."""
        if size > DATA_LIMIT:
            raise Refuse(f"constant data over {DATA_LIMIT} bytes")
        spot = self.next_data
        self.next_data += -(-max(size, 1) // 16) * 16 + 16
        return spot

    def type(self, t):
        s = t if isinstance(t, str) else (t.get("desugaredQualType") or t["qualType"])
        d = self.types.describe(s, 1)
        kind = d["kind"]
        if kind == "int" and d["bits"] <= 64:
            return T("int", d["bits"], d["signed"])
        if kind == "bool":
            return T("int", 8, False, name="_Bool")
        if kind == "pointer":
            return T("ptr", 64, False, to=d["pointee_c_type"])
        if kind == "function-pointer":
            return T("ptr", 64, False, to=None)
        if kind == "void":
            return T("void", 0)
        if kind in ("struct", "union"):
            return T("rec", 0, name=d["canonical"])
        if kind == "array":
            m = re.match(r"(.*?)\s*\[(\d*)\](.*)$", d["canonical"])
            if not m:
                raise Refuse("type the lift does not read", "an array type")
            return T("arr", 0, to=m.group(1).strip() + m.group(3), count=int(m.group(2)) if m.group(2) else None)
        if kind == "enum":
            if d["canonical"] in self.enums:
                return T("int", *self.enums[d["canonical"]])
            raise Refuse("enum", "an enum whose width is not established")
        if kind == "float":
            raise Refuse("float")
        if kind == "int":
            raise Refuse("integer over 64 bits")
        raise Refuse("type the lift does not read")

    def size(self, t):
        if t.kind in ("int", "ptr"):
            return t.bits // 8
        if t.kind == "rec":
            if t.name not in self.layouts:
                raise Refuse("struct without a layout")
            return self.layouts[t.name]["size_bits"] // 8
        if t.kind == "arr" and t.count is not None:
            return t.count * self.size(self.type(t.to))
        raise Refuse("type the lift does not read", "a size the compiler does not state")

    def field(self, record, path):
        if record not in self.layouts:
            raise Refuse("struct without a layout")
        for f in self.layouts[record]["fields"]:
            if f["name"] == path:
                if f["bit_field"]:
                    raise Refuse("bit-field")
                return f["offset_bits"] // 8
        raise Refuse("struct without a layout", "a member the layout does not name")


def list_items(init):
    """The elements of an initializer list, in order; the members after the last are zero.
    clang's JSON puts a list that has a filler (the value of every member no element gives) under
    array_filler, the filler first and then every element, and leaves inner empty: `int a[6] = {1, 2}`
    and `[4] = X` designators are written so. Read from inner alone, such a list was all zeros."""
    if "array_filler" in init:
        filler, *items = init["array_filler"]
        if filler.get("kind") != "ImplicitValueInitExpr":
            raise Refuse("initializer list", "a filler that is not zero")
        return [c for c in items if c.get("kind")]
    return [c for c in init.get("inner", []) if c.get("kind")]


class Layouts:
    """Record layouts looked up by name. A struct with no tag that a typedef names is printed by clang under its
    place in the file; the typedef is met later, in the AST, so the name is resolved when it is asked for."""

    def __init__(self, found, unnamed):
        self.found, self.unnamed, self.alias = found, unnamed, {}

    def resolve(self, name):
        if name in self.found:
            return name
        if name not in self.alias:
            import os
            for raw in self.found:
                m = re.match(r"(struct|union) \((?:unnamed|anonymous) at (.*):(\d+):(\d+)\)$", raw)
                if m and self.unnamed.get((os.path.basename(m.group(2)), int(m.group(3)), int(m.group(4)))) == name.split(" ", 1)[-1]:
                    self.alias[name] = raw
                    break
        return self.alias.get(name)

    def __contains__(self, name):
        return self.resolve(name) is not None

    def __getitem__(self, name):
        return self.found[self.resolve(name)]


class Context:
    """One run of straight-line evaluation: the wrappers opened so far and the memory in force."""

    def __init__(self, fn, env, memory, calls=True):
        self.fn, self.env, self.memory, self.wrappers, self.calls = fn, env, memory, [], calls

    def let(self, term):
        if re.fullmatch(r"[A-Za-z_]\w*|\(\d+ : UInt64\)", term):
            return term
        name = self.fn.fresh("v")
        self.wrappers.append(("let", name, term))
        return name

    def some(self, term):
        name = self.fn.fresh("v")
        self.wrappers.append(("some", name, term))
        return name

    def guard(self, holds):
        self.wrappers.append(("guard", holds))


class Function:
    def __init__(self, unit, node):
        self.unit, self.node, self.count = unit, node, 0
        self.parms = [n for n in node.get("inner", []) if n.get("kind") == "ParmVarDecl"]
        self.body = next(n for n in node["inner"] if n.get("kind") == "CompoundStmt")
        # a function first declared through a typedef of its type (`extern handler_fn name;`) has that typedef's name as
        # its type, with no result to read in it: the type behind the name is the one that says what comes back
        self.result = unit.type(unit.types.result(node["type"].get("desugaredQualType") or node["type"]["qualType"])["c_type"])
        self.size, self.boundaries, self.frame = 0, set(), {}
        self.fuel, self.loops, self.owner = "fuel", {}, {}
        self.labels, self.passed = {}, []   # a label of an open block: what follows it; the labels the path is past
        self.named, self.data, self.placed, self.indirect = {}, [], {}, False
        self.locals = {n["id"] for n in walk(node) if n.get("kind") in ("VarDecl", "ParmVarDecl")}   # named: parameter -> (symbol, internal, size, writable); data: (address, bytes)   # loops: definition name -> (parameter text, body)

    def slot(self, size):
        """A place in the frame, at an address made up as the other lane's Space.stack makes it: 16-aligned, 16 bytes
        apart, and drawn from one counter for the whole unit, so no two functions' frames meet."""
        if size > STACK_LIMIT:
            raise Refuse("stack memory over 4096 bytes")
        spot = self.unit.next_stack
        self.unit.next_stack += -(-max(size, 1) // 16) * 16 + 16
        return spot

    def initialize(self, address, t, init, cx):
        """An object in the frame given its first value: an expression, or a list whose missing members are zero."""
        if init.get("kind") in ("ImplicitCastExpr", "ParenExpr") and init["inner"][0].get("kind") == "InitListExpr" and t.kind != "int":
            init = init["inner"][0]
        if init.get("kind") in ("ImplicitCastExpr", "ParenExpr") and init["inner"][0].get("kind") == "StringLiteral":
            init = init["inner"][0]
        if init.get("kind") == "StringLiteral" and t.kind == "arr":   # char b[] = "...": its bytes, the rest zero
            content = string_bytes(init, self.unit.size(t))
            for at in range(0, len(content), 8):
                piece = content[at:at + 8]
                for k, n in pieces(len(piece)):
                    self.write(("memory", lit(address + at + k), T("int", n * 8)), lit(int.from_bytes(piece[k:k + n], "little")), cx)
            return
        if init.get("kind") != "InitListExpr":
            if t.kind == "rec":
                return self.copy(("memory", lit(address), t), init, cx)
            if t.kind not in ("int", "ptr"):
                raise Refuse("struct or union value", "an object copied whole")
            return self.write(("memory", lit(address), t), self.expr(init, cx)[0], cx)
        size = self.unit.size(t)
        name = self.fresh("m")
        cx.wrappers.append(("memory", name, f"(kFill {cx.memory} {lit(address)} (0 : UInt8) {size})"))
        cx.memory = name
        items = list_items(init)
        if t.kind == "arr":
            element = self.unit.type(t.to)
            places = [(address + k * self.unit.size(element), element) for k in range(len(items))]
        else:
            layout = self.unit.layouts[t.name]["fields"] if t.name in self.unit.layouts else None
            if layout is None or t.name.startswith("union"):
                raise Refuse("initializer list", "of a union or a struct without a layout")
            top = [f for f in layout if f["depth"] == 1]
            if any(f["bit_field"] or not f["name"] for f in top):
                raise Refuse("initializer list", "of a struct with a bit-field or an unnamed member")
            places = [(address + f["offset_bits"] // 8, self.unit.type(f["c_type"])) for f in top][:len(items)]
        for (at, et), item in zip(places, items):
            if item.get("kind") == "ImplicitValueInitExpr":
                continue
            if et.kind not in ("int", "ptr") or item.get("kind") == "InitListExpr":
                raise Refuse("initializer list", "a member that is itself a struct or an array")
            self.write(("memory", lit(at), et), self.expr(item, cx)[0], cx)

    def fresh(self, stem):
        self.count += 1
        return f"{stem}{self.count}"

    # ---------------------------------------------------------------- values

    def zero(self, term):
        return f"(prim equal {term} {lit(0)} : Bool)"

    def truth(self, holds):
        return f"(kBool {holds})"

    def flip(self, term):
        return f"(prim bit_xor {term} {lit(1)} : UInt64)"

    def convert(self, term, src, dst):
        """An integer or pointer of src as dst: cut when narrower, sign-extended when wider and signed."""
        if dst.name == "_Bool":
            return self.flip(self.truth(self.zero(term)))
        if dst.bits < src.bits:
            return cut(term, dst.bits)
        if dst.bits > src.bits and src.signed:
            return f"(kSext {term} {lit(src.sign)} {lit(dst.mask ^ src.mask)})"
        return term

    def literal(self, e):
        """The value of a constant expression when clang or its form states it, else None."""
        kind = e.get("kind")
        if kind in ("IntegerLiteral", "CharacterLiteral") or (kind == "ConstantExpr" and "value" in e):
            return int(e["value"])
        if kind in ("ParenExpr", "ConstantExpr") or (kind in ("ImplicitCastExpr", "CStyleCastExpr") and e.get("castKind") in ("IntegralCast", "NoOp")):
            return self.literal(e["inner"][0])
        if kind == "UnaryOperator" and e.get("opcode") == "-":
            v = self.literal(e["inner"][0])
            return None if v is None else -v
        if kind == "DeclRefExpr" and e["referencedDecl"].get("kind") == "EnumConstantDecl":
            return self.unit.constants.get(e["referencedDecl"]["id"])
        return None

    def expr(self, e, cx):
        """(term, type) of an rvalue."""
        kind = e["kind"]
        if kind in ("ParenExpr", "ConstantExpr") and "value" not in e:
            return self.expr(e["inner"][0], cx)
        t = self.unit.type(e["type"])
        if kind in ("IntegerLiteral", "CharacterLiteral", "ConstantExpr"):
            return lit(int(e["value"]) & t.mask), t
        if kind == "DeclRefExpr":
            ref = e["referencedDecl"]
            if ref["kind"] == "EnumConstantDecl":
                if ref["id"] not in self.unit.constants:
                    raise Refuse("enum", "a constant whose value is not established")
                return lit(self.unit.constants[ref["id"]] & t.mask), t
            if ref["kind"] == "FunctionDecl":
                raise Refuse("function address as a value")
            raise Refuse("node: DeclRefExpr", "an object read without a conversion")
        if kind in ("ImplicitCastExpr", "CStyleCastExpr"):
            return self.cast(e, t, cx)
        if kind == "UnaryOperator":
            return self.unary(e, t, cx)
        if kind == "BinaryOperator":
            return self.binary(e, t, cx)
        if kind == "ConditionalOperator":
            c, _ = self.expr(e["inner"][0], cx)
            return self.choose(self.zero(c), lambda s: self.expr(e["inner"][2], s)[0], lambda s: self.expr(e["inner"][1], s)[0], cx), t
        if kind == "CallExpr":
            return self.call(e, t, cx)
        if kind == "CompoundAssignOperator":   # used as a value: the value written; the place is worked out once
            return self.read(self.compound(e, cx), cx)[0], t
        if kind == "GenericSelectionExpr":
            chosen = [a for a in e.get("inner", []) if a.get("selected")]
            if len(chosen) != 1 or not chosen[0].get("inner"):
                raise Refuse("GenericSelectionExpr", "no association clang marks as selected")
            return self.expr(chosen[0]["inner"][-1], cx)
        if kind == "StmtExpr":
            return self.statement_value(e, t, cx)
        if kind == "UnaryExprOrTypeTraitExpr" and e.get("name") == "sizeof":
            of = e.get("argType") or (e["inner"][0]["type"] if e.get("inner") else None)
            if of is None:
                raise Refuse("sizeof or alignof")
            return lit(self.unit.size(self.unit.type(of))), t
        if kind in ("MemberExpr", "ArraySubscriptExpr"):
            raise Refuse("node: " + kind, "an object read without a conversion")
        from .census import STATEMENTS
        raise Refuse(STATEMENTS.get(kind) or "node: " + kind)

    def choose(self, is_zero, when_zero, otherwise, cx):
        """A value picked by a condition; a branch that reads memory or divides is evaluated only when taken."""
        a, b = Context(self, cx.env, cx.memory, calls=False), Context(self, cx.env, cx.memory, calls=False)
        x, y = when_zero(a), otherwise(b)
        if a.env is not cx.env or b.env is not cx.env or a.memory != cx.memory or b.memory != cx.memory:
            raise Refuse("effect in a condition", "a write on one side of &&, || or ?:, kept only when that side runs")
        if not a.wrappers and not b.wrappers:
            return cx.let(f"(if {is_zero} then {x} else {y})")
        some = "(ctor Option.some [UInt64] %s)"
        return cx.some(f"(if {is_zero} then {render(a.wrappers, some % x, WORD)} else {render(b.wrappers, some % y, WORD)})")

    def call(self, e, t, cx):
        """A direct call, answered by the imports map: the callee's own lift, or a recorded answer. Never inlined."""
        f = e["inner"][0]
        while f.get("kind") in ("ImplicitCastExpr", "ParenExpr"):
            f = f["inner"][0]
        if f.get("kind") != "DeclRefExpr" or f["referencedDecl"]["kind"] != "FunctionDecl":
            return self.indirect_call(e, t, cx)
        name = f["referencedDecl"]["name"]
        if name == "__builtin_constant_p" and len(e["inner"]) == 2:
            return lit(self.constant_p(e["inner"][1])), t
        if name in INLINE and len(e["inner"]) == 3:   # a hint to the compiler: its value is its first argument's
            self.expr(e["inner"][2], cx)
            return self.expr(e["inner"][1], cx)[0], t
        if name.startswith("__builtin_"):
            raise Refuse("compiler builtin: " + name)
        if not cx.calls:
            raise Refuse("call", "a call inside a condition, whose memory would differ by the branch taken")
        if len(e["inner"]) - 1 > 6:
            raise Refuse("more than six arguments")
        terms = []
        for a in e["inner"][1:]:
            term, ta = self.expr(a, cx)
            if ta.kind not in ("int", "ptr"):
                raise Refuse("struct or union value", "as an argument")
            terms.append(cx.let(term))
        variadic = "..." in f["type"]["qualType"]
        self.boundaries.add((name, len(terms), variadic))
        ran, memory, whole = self.fresh("ran"), self.fresh("m"), self.fresh("u")
        padded = terms + [lit(0)] * (6 - len(terms))
        cx.wrappers.append(("call", ran, memory, whole, f"(kImport imports {lit(import_id(name))} {cx.memory} {' '.join(padded)})"))
        cx.memory = memory
        return (lit(0) if t.kind == "void" else cx.let(cut(whole, t.bits))), t   # the register comes back whole; a narrower result is its low bits

    def constant_p(self, a):
        """1 for a constant clang states; 0 for a value read only from the function's own parameters, which a body
        compiled on its own cannot know; anything else (a local, a global, a call) is refused, as -O2 may fold it either way."""
        if self.literal(a) is not None:
            return 1
        names = [n for n in walk(a) if n.get("kind") == "DeclRefExpr"]
        if names and all(n["referencedDecl"]["kind"] == "ParmVarDecl" for n in names) \
                and not any(n.get("kind") in ("CallExpr", "StmtExpr", "UnaryOperator") and n.get("opcode", "") in ("", "*", "++", "--") for n in walk(a)):
            return 0
        raise Refuse("__builtin_constant_p", "of a value the compiler may or may not fold")

    def indirect_call(self, e, t, cx):
        """A call through a pointer, as the other lane writes one: the target is looked up in the callbacks map, and the
        stand-in found there is taken to write nothing. Not found is none."""
        f = e["inner"][0]
        while f.get("kind") in ("ParenExpr",) or (f.get("kind") == "ImplicitCastExpr" and f.get("castKind") == "FunctionToPointerDecay"
                                                  and f["inner"][0].get("kind") in ("UnaryOperator", "ParenExpr")):
            f = f["inner"][0]
        if f.get("kind") == "UnaryOperator" and f.get("opcode") == "*":
            f = f["inner"][0]
        if len(e["inner"]) - 1 > 6:
            raise Refuse("more than six arguments", "a call through a pointer")
        target, tt = self.expr(f, cx)
        if tt.kind != "ptr":
            raise Refuse("call through a pointer", "a callee the lift does not read as an address")
        target = cx.let(target)
        terms = []
        for a in e["inner"][1:]:
            term, ta = self.expr(a, cx)
            if ta.kind not in ("int", "ptr"):
                raise Refuse("struct or union value", "as an argument")
            terms.append(cx.let(term))
        self.indirect = True
        result = cx.some(f"(kCall callbacks {target} {' '.join(terms + [lit(0)] * (6 - len(terms)))})")
        return (lit(0) if t.kind == "void" else cx.let(cut(result, t.bits))), t

    def cast(self, e, t, cx):
        how, inner = e.get("castKind"), e["inner"][0]
        if how == "LValueToRValue":
            return self.read(self.place(inner, cx), cx)
        if how == "ArrayToPointerDecay":
            where = self.place(inner, cx)
            if where[0] != "memory":
                raise Refuse("array local")
            return where[1], t
        if how == "NullToPointer":
            return lit(0), t
        if how == "ToVoid":
            self.expr(inner, cx)
            return lit(0), t
        if how in ("FunctionToPointerDecay", "BuiltinFnToFnPtr"):
            raise Refuse("function address as a value")
        if how not in ("NoOp", "IntegralCast", "IntegralToBoolean", "PointerToBoolean", "BitCast", "PointerToIntegral", "IntegralToPointer"):
            raise Refuse(f"conversion: {how}")
        term, src = self.expr(inner, cx)
        if t.kind == "void":
            return lit(0), t
        if src.kind not in ("int", "ptr") or t.kind not in ("int", "ptr"):
            raise Refuse(f"conversion: {how}", "between other than integers and pointers")
        return self.convert(term, src, t), t

    def unary(self, e, t, cx):
        op, inner = e["opcode"], e["inner"][0]
        if op in ("*",):
            raise Refuse("node: UnaryOperator *", "an object read without a conversion")
        if op == "&":
            where = self.place(inner, cx)
            if where[0] != "memory":
                raise Refuse("address of an object", "the address of a local held in no frame")
            return where[1], t
        if op in ("++", "--"):   # used as a value: the new value before, the old after
            where = self.place(inner, cx)
            old, _ = self.read(where, cx)
            old = cx.let(old)
            self.effect(e, cx, where=where, old=old)
            return (old if e.get("isPostfix") else self.read(where, cx)[0]), t
        if op == "__extension__":
            return self.expr(inner, cx)
        term, src = self.expr(inner, cx)
        if op == "!":
            return self.truth(self.zero(term)), t
        if op == "+":
            return term, t
        if op == "-":
            return cut(f"(kNeg {term})", t.bits), t
        if op == "~":
            return f"(prim bit_xor {term} {lit(t.mask)} : UInt64)", t
        raise Refuse("node: UnaryOperator " + op)

    def scaled(self, index, it, element, cx):
        """An index as a count of bytes: widened to 64 bits by its sign, times the element's size."""
        wide = self.convert(index, it, T("int", 64, it.signed))
        size = self.unit.size(element)
        return wide if size == 1 else f"(kMul {wide} {lit(size)})"

    def binary(self, e, t, cx):
        op = e["opcode"]
        if op == ",":
            self.effect(e["inner"][0], cx)
            return self.expr(e["inner"][1], cx)
        if op == "=":   # an assignment used as a value: the value written
            term = cx.let(self.expr(e["inner"][1], cx)[0])   # the right side first, as clang compiles it
            self.write(self.place(e["inner"][0], cx), term, cx)
            return term, t
        if op in ("&&", "||"):
            a, _ = self.expr(e["inner"][0], cx)
            rest = lambda s: self.flip(self.truth(self.zero(self.expr(e["inner"][1], s)[0])))
            if op == "&&":
                return self.choose(self.zero(a), lambda s: lit(0), rest, cx), t
            return self.choose(self.zero(a), rest, lambda s: lit(1), cx), t
        (a, ta), (b, tb) = self.expr(e["inner"][0], cx), self.expr(e["inner"][1], cx)
        if op in ("<", ">", "<=", ">=", "==", "!="):
            if ta.kind == "ptr" or tb.kind == "ptr":
                ta = WORD64
            if op in (">", "<="):
                a, b = b, a
            if op in ("==", "!="):
                holds = f"(prim equal {a} {b} : Bool)"
            elif ta.signed:
                holds = f"(kSlt {a} {b} {lit(ta.sign)})"
            else:
                holds = f"(prim less_than {a} {b} : Bool)"
            term = self.truth(holds)
            return (self.flip(term) if op in ("!=", "<=", ">=") else term), t
        if ta.kind == "ptr" or tb.kind == "ptr":
            if op == "-" and ta.kind == "ptr" and tb.kind == "ptr":
                raise Refuse("pointer difference")
            if op not in ("+", "-") or (op == "-" and tb.kind == "ptr"):
                raise Refuse("node: BinaryOperator " + op, "on a pointer")
            (p, tp), (i, ti) = ((a, ta), (b, tb)) if ta.kind == "ptr" else ((b, tb), (a, ta))
            if tp.to is None:
                raise Refuse("pointer arithmetic on a function pointer")
            step = self.scaled(i, ti, self.unit.type(tp.to), cx)
            return f"({'kAdd' if op == '+' else 'kSub'} {p} {step})", t
        return self.arithmetic(op, a, b, t, tb, e["inner"][1], cx), t

    def arithmetic(self, op, a, b, t, tb, bnode, cx):
        if op in ("+", "-", "*"):
            return cut(f"({ {'+': 'kAdd', '-': 'kSub', '*': 'kMul'}[op]} {a} {b})", t.bits)
        if op in ("&", "|", "^"):
            return f"(prim {'bit_and' if op == '&' else 'bit_or' if op == '|' else 'bit_xor'} {a} {b} : UInt64)"
        if op in ("<<", ">>"):
            amount = self.literal(bnode)
            if amount is None:
                cx.guard(f"(prim less_than {b} {lit(t.bits)} : Bool)")   # undefined at the width or more
            elif not 0 <= amount < t.bits:
                raise Refuse("shift by a variable", "a shift by a constant outside the width")
            if op == "<<":
                return cut(f"(kShl {a} {b})", t.bits)
            return f"(kAshr {a} {b} {lit(t.sign)} {lit(t.mask)})" if t.signed else f"(kShr {a} {b})"
        if op in ("/", "%"):
            if t.signed:
                return cx.some(f"({'kSdiv' if op == '/' else 'kSrem'} {a} {b} {lit(t.sign)} {lit(t.mask)})")
            return cx.some(f"({'kUdiv' if op == '/' else 'kUrem'} {a} {b})")
        raise Refuse("node: BinaryOperator " + op)

    # ---------------------------------------------------------------- places

    def place(self, e, cx):
        """("local", id, type) or ("memory", address term, type)."""
        kind = e["kind"]
        if kind == "ParenExpr":
            return self.place(e["inner"][0], cx)
        t = self.unit.type(e["type"])
        if kind == "DeclRefExpr":
            ref = e["referencedDecl"]
            if ref["kind"] not in ("VarDecl", "ParmVarDecl"):
                raise Refuse("function address as a value" if ref["kind"] == "FunctionDecl" else "node: DeclRefExpr")
            if ref["id"] in self.frame:
                return "memory", lit(self.frame[ref["id"]]), t
            if ref["id"] not in cx.env:
                if ref["id"] in self.locals:
                    raise Refuse("read of a local before it is set", "a local whose declaration the path did not pass")
                return "memory", self.global_address(ref, t), t
            return "local", ref["id"], t
        if kind == "StringLiteral":
            return "memory", lit(self.place_data(("string", e["id"]), string_bytes(e, self.unit.size(t)))), t
        if kind == "PredefinedExpr" and e.get("inner"):   # __func__ and its kin: the string clang states
            return self.place(e["inner"][0], cx)
        if kind == "UnaryOperator" and e.get("opcode") == "*":
            return "memory", self.expr(e["inner"][0], cx)[0], t
        if kind == "ArraySubscriptExpr":
            (a, ta), (b, tb) = self.expr(e["inner"][0], cx), self.expr(e["inner"][1], cx)
            (p, _), (i, ti) = ((a, ta), (b, tb)) if ta.kind == "ptr" else ((b, tb), (a, ta))
            return "memory", cx.let(f"(kAdd {p} {self.scaled(i, ti, t, cx)})"), t
        if kind == "MemberExpr":
            path, base = [e.get("name", "")], e["inner"][0]
            while not e.get("isArrow") and base.get("kind") == "MemberExpr" and not base.get("name"):
                e, base = base, base["inner"][0]   # a member of an unnamed struct or union: the path runs through it
            if e.get("isArrow"):
                address, bt = self.expr(base, cx)
                if bt.to is None:
                    raise Refuse("read or write through a pointer", "a member of a function pointer")
                record = self.unit.type(bt.to)
            else:
                where = self.place(base, cx)
                if where[0] != "memory":
                    raise Refuse("struct or union value", "a struct held in a local")
                address, record = where[1], where[2]
            if record.kind != "rec":
                raise Refuse("struct or union value")
            offset = self.unit.field(record.name, ".".join(p for p in path if p))
            return "memory", (address if offset == 0 else cx.let(f"(kAdd {address} {lit(offset)})")), t
        raise Refuse("node: " + kind, "as a place")

    def read(self, where, cx):
        kind, at, t = where
        if kind == "local":
            if cx.env[at][0] is None:
                raise Refuse("read of a local before it is set")
            return cx.env[at]
        if t.kind == "arr":
            return at, t
        if t.kind not in ("int", "ptr"):
            raise Refuse("struct or union value")
        value = cx.some(f"(kLoad{t.bits // 8} {cx.memory} {at})")
        if t.name == "_Bool":
            # C gives a _Bool byte other than 0 or 1 no meaning, and a compiler may test it either way: no answer, so no claim
            cx.guard(f"(prim less_than {value} {lit(2)} : Bool)")
        return value, t

    def write(self, where, term, cx):
        kind, at, t = where
        if kind == "local":
            cx.env = {**cx.env, at: (cx.let(term), t)}
            return
        if t.kind not in ("int", "ptr"):
            raise Refuse("struct or union value")
        name = self.fresh("m")
        cx.wrappers.append(("memory", name, f"(kStore{t.bits // 8} {cx.memory} {at} {term})"))
        cx.memory = name

    # ---------------------------------------------------------------- statements

    def effect(self, e, cx, where=None, old=None):
        """An expression statement: an assignment, an increment, or a value thrown away."""
        kind = e["kind"]
        if kind == "ParenExpr":
            return self.effect(e["inner"][0], cx)
        if kind == "BinaryOperator" and e["opcode"] == "=":
            if self.unit.type(e["type"]).kind == "rec":   # a whole struct: clang works the place out first
                return self.copy(self.place(e["inner"][0], cx), e["inner"][1], cx)
            term = cx.let(self.expr(e["inner"][1], cx)[0])   # C leaves the order open: the right side first, as clang compiles it
            return self.write(self.place(e["inner"][0], cx), term, cx)
        if kind == "CompoundAssignOperator":
            self.compound(e, cx)
            return
        if kind == "UnaryOperator" and e["opcode"] in ("++", "--"):
            if where is None:
                where = self.place(e["inner"][0], cx)
            t = where[2]
            if old is None:
                old, t = self.read(where, cx)
            step = lit(1) if t.kind == "int" else lit(self.unit.size(self.unit.type(t.to))) if t.to else None
            if step is None:
                raise Refuse("pointer arithmetic on a function pointer")
            return self.write(where, cut(f"({'kAdd' if e['opcode'] == '++' else 'kSub'} {old} {step})", t.bits), cx)
        self.expr(e, cx)

    def compound(self, e, cx):
        """x OP= e; the place written. The right side comes first: to a call in it the assignment is one evaluation
        (C11 6.5.16.2p3), so x is read after the call has returned, with what the call wrote there."""
        op = e["opcode"][:-1]
        b, tb = self.expr(e["inner"][1], cx)
        b = cx.let(b)
        where = self.place(e["inner"][0], cx)
        old, t = self.read(where, cx)
        if t.kind == "ptr":
            if op not in ("+", "-") or t.to is None:
                raise Refuse("node: CompoundAssignOperator", "on a pointer")
            step = self.scaled(b, tb, self.unit.type(t.to), cx)
            self.write(where, f"({'kAdd' if op == '+' else 'kSub'} {old} {step})", cx)
            return where
        mid = self.unit.type(e["computeResultType"])
        if mid.kind != "int" or tb.kind != "int":
            raise Refuse("node: CompoundAssignOperator", "on other than integers")
        value = self.arithmetic(op, self.convert(old, t, mid), b, mid, tb, e["inner"][1], cx)
        self.write(where, self.convert(value, mid, t), cx)
        return where

    def done(self, memory, value):
        return f"(ctor Option.some [Ran] (ctor Ran.returned {memory} {value}))"

    def run(self, stmts, env, memory):
        """The term of a list of statements and all that follows them."""
        if not stmts:
            if self.result.kind != "void":
                raise Refuse("a path that ends without a result")
            return self.done(memory, lit(0))
        s, rest = stmts[0], stmts[1:]
        kind, cx = s["kind"], Context(self, env, memory)

        def close(body):
            text = render(cx.wrappers, body, NONE)
            self.size += len(text)
            if len(text) > LIMIT or self.size > 8 * LIMIT:
                raise Refuse("too many paths", "an if that does not return, repeated")
            return text

        if kind == "CompoundStmt":
            inner = s.get("inner", [])
            kept = dict(self.labels)
            for i, c in enumerate(inner):   # a label of this block, and what follows it, while the block is open
                while c.get("kind") == "LabelStmt":
                    self.labels[c["declId"]] = [c] + inner[i + 1:] + rest
                    c = labelled(c)
            try:
                return self.run(inner + rest, env, memory)
            finally:
                self.labels = kept
        if kind == "LabelStmt":   # met in order: the statement it names; a jump to it from below would be a jump back
            self.passed.append(s["declId"])
            try:
                return self.run([labelled(s)] + rest, env, memory)
            finally:
                self.passed.pop()
        if kind == "GotoStmt":
            # A jump forward is what follows the label, run from here with the locals as they are now. What follows
            # the goto itself is never run. A jump back would be a loop with no fuel, and is refused.
            target = s["targetLabelDeclId"]
            if target in self.passed:
                raise Refuse("goto", "a jump back")
            if target not in self.labels:
                raise Refuse("goto", "into a block the jump is not inside")
            try:
                return self.run(self.labels[target], env, memory)
            except KeyError:
                raise Refuse("goto", "over a declaration")
        if kind == "NullStmt":
            return self.run(rest, env, memory)
        if kind == "ReturnStmt":
            if not s.get("inner"):
                return self.done(memory, lit(0))
            term, t = self.expr(s["inner"][0], cx)
            return close(self.done(cx.memory, term if t.kind != "void" else lit(0)))
        if kind == "DeclStmt":
            self.declare(s, cx)
            return close(self.run(rest, cx.env, cx.memory))
        if kind == "UorcIf":
            c, _ = self.expr(s["cond"], cx)
            return close(f"(if {self.zero(c)} then {self.run(s['no'], cx.env, cx.memory)} else {self.run(s['yes'], cx.env, cx.memory)})")
        if kind == "IfStmt":
            if s.get("hasVar") or s.get("hasInit"):
                raise Refuse("node: IfStmt", "with a declaration")
            parts = s["inner"]
            c, _ = self.expr(parts[0], cx)
            yes = [parts[1]]
            no = [parts[2]] if len(parts) > 2 else []
            a = self.run(yes + ([] if returns(yes) else rest), cx.env, cx.memory)
            b = self.run(no + ([] if returns(no) else rest), cx.env, cx.memory)
            return close(f"(if {self.zero(c)} then {b} else {a})")
        if kind == "ForStmt":
            init, var, cond, step, body = (s.get("inner", []) + [{}] * 5)[:5]
            if var.get("kind"):
                raise Refuse("loop", "a for whose condition declares a variable")
            loop = {"kind": "UorcLoop", "cond": cond if cond.get("kind") else None, "step": step if step.get("kind") else None, "body": body, "do": False}
            return self.run(([init] if init.get("kind") else []) + [loop] + rest, env, memory)
        if kind == "WhileStmt":
            if len(s.get("inner", [])) != 2:
                raise Refuse("loop", "a while whose condition declares a variable")
            return self.run([{"kind": "UorcLoop", "cond": s["inner"][0], "step": None, "body": s["inner"][1], "do": False}] + rest, env, memory)
        if kind == "DoStmt":
            return self.run([{"kind": "UorcLoop", "cond": s["inner"][1], "step": None, "body": s["inner"][0], "do": True}] + rest, env, memory)
        if kind == "UorcLoop":
            return close(self.loop(s, rest, cx))
        if kind in ("BreakStmt", "ContinueStmt"):
            if s["id"] not in self.owner:
                raise Refuse("switch" if kind == "BreakStmt" else "loop", "a break or continue the lift does not place")
            exit_, again = self.owner[s["id"]]
            if again is None and kind == "ContinueStmt":
                raise Refuse("loop", "a continue the lift does not place")
            return self.run(exit_ if kind == "BreakStmt" else again, env, memory)
        if kind == "UorcTest":   # the end of a do-while turn: round again while the condition holds
            c, _ = self.expr(s["cond"], cx)
            return close(f"(if {self.zero(c)} then {self.run(s['exit'], cx.env, cx.memory)} else {self.run([s['back']], cx.env, cx.memory)})")
        if kind == "UorcBack":   # round the loop again: one unit of fuel spent
            name, ids = s["loop"]
            args = "".join(" " + cx.env[i][0] for i in ids)
            return close(f"({name}@@GIVES@@ {cx.memory} callbacks@@IMPORTS@@ {self.fuel}{args})")
        if kind == "SwitchStmt":
            return close(self.switch(s, rest, cx))
        if kind in ("CaseStmt", "DefaultStmt"):
            raise Refuse("switch", "a case label inside a block of its switch")
        if kind == "IndirectGotoStmt":
            raise Refuse("goto", "to a computed address")
        if kind in ("GCCAsmStmt", "MSAsmStmt"):
            raise Refuse("inline assembly")
        if kind == "AttributedStmt":   # fallthrough, likely, unlikely: an attribute changes nothing the model computes
            inner = [c for c in s.get("inner", []) if not c.get("kind", "").endswith("Attr")]
            if len(inner) != 1:
                raise Refuse("statement the lift does not read", kind)
            return self.run(inner + rest, cx.env, cx.memory)
        if "type" not in s:   # a statement this lift has no rule for (an attributed or a null statement, ...), not an expression
            raise Refuse("statement the lift does not read", kind)
        self.effect(s, cx)
        return close(self.run(rest, cx.env, cx.memory))

    def copy(self, where, source, cx):
        """A struct or union assigned whole: its bytes read from the source object, then written, eight at a time."""
        while source.get("kind") in ("ParenExpr",) or (source.get("kind") == "ImplicitCastExpr" and source.get("castKind") in ("LValueToRValue", "NoOp")):
            source = source["inner"][0]
        src = self.place(source, cx)
        if src[0] != "memory" or where[0] != "memory":
            raise Refuse("struct or union value", "copied from a value that is not an object in memory")
        size = self.unit.size(where[2])
        if size > 1024:
            raise Refuse("struct or union value", "copied whole, over 1024 bytes")
        values = []
        for at, n in pieces(size):   # every byte read before any is written: a copy onto itself stays itself
            values.append(cx.some(f"(kLoad{n} {cx.memory} {src[1] if at == 0 else cx.let(f'(kAdd {src[1]} {lit(at)})')})"))
        for (at, n), v in zip(pieces(size), values):
            self.write(("memory", where[1] if at == 0 else cx.let(f"(kAdd {where[1]} {lit(at)})"), T("int", n * 8)), v, cx)

    def place_data(self, key, content):
        """Constant data placed once per function at an address made up for it; stored before the body runs."""
        if key not in self.placed:
            self.placed[key] = self.unit.constant(len(content))
            self.data.append((self.placed[key], content))
        return self.placed[key]

    def global_address(self, ref, t):
        """A global's address: constant data with a value the file states is placed, as the other lane places it;
        anything else is memory at an address given by a parameter named for the symbol, one per symbol."""
        g = self.unit.globals.get(ref.get("name"))
        if g is None or g.get("kind") != "VarDecl":
            raise Refuse("global variable", "one the file does not declare at its top")
        if g.get("tls"):
            raise Refuse("global variable", "thread-local state")
        qual = g["type"]["qualType"]
        constant = qual.startswith("const ") and "volatile" not in qual and "*" not in qual and g.get("init")
        if constant:
            try:
                return lit(self.place_data(("global", g["name"]), self.constant_bytes(self.unit.type(g["type"]), g)))
            except Refuse:
                pass   # a value the lift does not work out: the global is memory like any other
        internal = g.get("storageClass") == "static"
        stem = symbol(g["name"])
        param = "g_" + stem + ("_u@@UNIT@@" if internal else "")
        size = self.unit.size(self.unit.type(g["type"]))
        self.named[param] = (g["name"], internal, size, not qual.startswith("const "))
        return param

    def constant_bytes(self, t, g):
        init = next((c for c in g.get("inner", []) if not c.get("kind", "").endswith("Attr")), None)
        size = self.unit.size(t)
        if init is None:
            raise Refuse("global variable", "constant data without a value")
        while init.get("kind") in ("ImplicitCastExpr", "ParenExpr") and init["inner"][0].get("kind") in ("InitListExpr", "StringLiteral"):
            init = init["inner"][0]
        if init.get("kind") == "StringLiteral":
            return string_bytes(init, size)
        if t.kind in ("int", "ptr"):
            v = self.literal(init)
            if v is None or t.kind == "ptr":
                raise Refuse("global variable", "constant data the lift does not work out")
            return (v & t.mask).to_bytes(size, "little")
        if t.kind == "arr" and init.get("kind") == "InitListExpr":
            element = self.unit.type(t.to)
            if element.kind != "int":
                raise Refuse("global variable", "constant data the lift does not work out")
            out = b""
            for item in list_items(init):
                v = 0 if item.get("kind") == "ImplicitValueInitExpr" else self.literal(item)
                if v is None:
                    raise Refuse("global variable", "constant data the lift does not work out")
                out += (v & element.mask).to_bytes(element.bits // 8, "little")
            return out + bytes(size - len(out))
        raise Refuse("global variable", "constant data the lift does not work out")

    def declare(self, s, cx):
        for d in s.get("inner", []):
            if d["kind"] != "VarDecl":
                continue   # a type declared in a body
            if d.get("storageClass") in ("static", "extern"):
                raise Refuse("static or extern local")
            t = self.unit.type(d["type"])
            init = next((c for c in d.get("inner", []) if not c.get("kind", "").endswith("Attr")), None) if d.get("init") else None
            if t.kind not in ("int", "ptr") or d["id"] in self.taken:
                if t.kind == "arr" and t.count is None:
                    raise Refuse("array local", "of a size the compiler does not state")
                self.frame[d["id"]] = self.slot(self.unit.size(t))   # a fresh place each time the declaration is met
                if init:
                    self.initialize(self.frame[d["id"]], t, init, cx)
                continue
            # the initializer first, then the locals as it left them: `char c = *p++;` moves p, and locals read before
            # the initializer ran would put the old p back
            value = cx.let(self.expr(init, cx)[0]) if init else None
            cx.env = {**cx.env, d["id"]: (value, t)}

    def statement_value(self, e, t, cx):
        """A GNU statement expression: its statements run in order, straight through; its value is the last one's."""
        stmts = [c for c in e["inner"][0].get("inner", []) if c.get("kind")]
        for k, st in enumerate(stmts):
            kind = st["kind"]
            if kind == "DeclStmt":
                self.declare(st, cx)
            elif kind == "NullStmt":
                pass
            elif kind.endswith("Stmt") and kind not in ("CompoundStmt",):
                from .census import STATEMENTS
                raise Refuse("statement expression", "holding " + (STATEMENTS.get(kind) or kind))
            elif kind == "CompoundStmt":
                raise Refuse("statement expression", "holding a block")
            elif k == len(stmts) - 1 and t.kind != "void":
                return self.expr(st, cx)
            else:
                self.effect(st, cx)
        return lit(0), t

    def switch(self, s, rest, cx):
        """A switch as a chain of tests: each case runs from its label to the end of the body (falling through) and
        then what follows the switch; break goes to what follows. A label inside a nested block is refused."""
        if s.get("hasVar") or s.get("hasInit") or len(s.get("inner", [])) != 2:
            raise Refuse("switch", "with a declaration")
        v, vt = self.expr(s["inner"][0], cx)
        v = cx.let(v)
        body = s["inner"][1]
        items = body.get("inner", []) if body.get("kind") == "CompoundStmt" else [body]
        flat, labels, default = [], [], None   # flat: the statements in order; labels: (low, high, index)
        for item in [c for c in items if c.get("kind")]:
            while item.get("kind") in ("CaseStmt", "DefaultStmt"):
                if item["kind"] == "DefaultStmt":
                    default = len(flat)
                    item = item["inner"][0]
                    continue
                parts = [c for c in item["inner"] if c.get("kind")]
                low = self.literal(parts[0])
                high = self.literal(parts[1]) if len(parts) == 3 else low   # GNU case low ... high
                if low is None or high is None:
                    raise Refuse("switch", "a case whose value is not stated")
                if (high & vt.mask) < (low & vt.mask):
                    raise Refuse("switch", "a case range that crosses zero")
                labels.append((low & vt.mask, high & vt.mask, len(flat)))
                item = parts[-1]
            if any(n.get("kind") in ("CaseStmt", "DefaultStmt") for n in walk(item)):
                raise Refuse("switch", "a case label inside a block of its switch")
            flat.append(item)
        mark_breaks(body, self.owner, (rest, None))
        term = self.run(flat[default:] + rest, cx.env, cx.memory) if default is not None else self.run(rest, cx.env, cx.memory)
        for low, high, at in reversed(labels):
            holds = f"(prim equal {v} {lit(low)} : Bool)" if low == high else \
                f"(prim less_than (kSub {v} {lit(low)}) {lit(high - low + 1)} : Bool)"
            term = f"(if {holds} then {self.run(flat[at:] + rest, cx.env, cx.memory)} else {term})"
        return term

    def loop(self, s, rest, cx):
        """A loop as its own definition, matching on the fuel first: each turn costs one, and out of fuel is none.
        It takes the memory and every local set where it starts; what follows the loop runs inside it, on the way out."""
        name = f"@@NAME@@_l{len(self.loops)}"
        self.loops[name] = None
        ids = [i for i, (term, _) in cx.env.items() if term is not None]
        inner = {i: ((self.fresh("x") if i in ids else None), t) for i, (_, t) in cx.env.items()}
        back = {"kind": "UorcBack", "loop": (name, ids)}
        again = ([s["step"]] if s["step"] else []) + [back]
        if s["do"]:
            again = [{"kind": "UorcTest", "cond": s["cond"], "exit": rest, "back": back}]
        mark(s["body"], self.owner, (rest, again))
        if s["do"] or s["cond"] is None:
            head = [s["body"]] + again
        else:
            head = [{"kind": "UorcIf", "cond": s["cond"], "yes": [s["body"]] + again, "no": rest}]
        saved, self.fuel = self.fuel, "rest"
        body = self.run(head, inner, "memory")
        self.fuel = saved
        self.loops[name] = ("".join(f", {inner[i][0]} : UInt64" for i in ids), f"(match fuel | Nat.zero => {NONE} | Nat.succ rest => {body})")
        args = "".join(" " + cx.env[i][0] for i in ids)
        return f"({name}@@GIVES@@ {cx.memory} callbacks@@IMPORTS@@ {self.fuel}{args})"


def pieces(n):
    """(offset, size) of the stores of 8, 4, 2 and 1 bytes that make up n bytes."""
    out, at = [], 0
    for size in (8, 4, 2, 1):
        while n - at >= size:
            out.append((at, size))
            at += size
    return out


def string_bytes(e, size):
    """The bytes of a string literal, its closing zero and any zero padding up to size, from the text clang prints."""
    import codecs
    text = e.get("value", "")
    if not (text.startswith('"') and text.endswith('"')):
        raise Refuse("StringLiteral", "a wide or prefixed string")
    raw = codecs.escape_decode(text[1:-1].encode("latin-1", "backslashreplace"))[0]
    if len(raw) > size:
        raise Refuse("StringLiteral", "longer than its array")
    return raw + bytes(size - len(raw))


def stores(memory, data, fresh):
    """Wrappers storing constant data at its places before the body runs."""
    out = []
    for spot, content in data:
        for at in range(0, len(content), 8):
            piece = content[at:at + 8]
            for k, n in pieces(len(piece)):
                name = fresh("m")
                out.append(("memory", name, f"(kStore{n} {memory} {lit(spot + at + k)} {lit(int.from_bytes(piece[k:k + n], 'little'))})"))
                memory = name
    return out, memory


def mark(node, owner, target, kinds=("BreakStmt", "ContinueStmt")):
    """Each break and continue of a loop's own body, not of a loop inside it, mapped to where it goes; inside a switch
    only continue belongs to the loop."""
    if node.get("kind") in kinds:
        owner[node["id"]] = target
    for c in node.get("inner", []) if node.get("kind") else []:
        if not c.get("kind") or c["kind"] in ("ForStmt", "WhileStmt", "DoStmt"):
            continue
        mark(c, owner, target, ("ContinueStmt",) if c["kind"] == "SwitchStmt" else kinds)


def mark_breaks(node, owner, target):
    """Each break of a switch's own body, not of a loop or switch inside it: it goes to what follows the switch."""
    for c in node.get("inner", []) if node.get("kind") else []:
        if not c.get("kind") or c["kind"] in ("ForStmt", "WhileStmt", "DoStmt", "SwitchStmt"):
            continue
        if c["kind"] == "BreakStmt":
            owner[c["id"]] = target
        mark_breaks(c, owner, target)


def labelled(s):
    """The statement a label names."""
    inner = [c for c in s.get("inner", []) if c.get("kind") and not c["kind"].endswith("Attr")]
    if len(inner) != 1:
        raise Refuse("goto", "a label naming no one statement")
    return inner[0]


def returns(stmts):
    """True when every path of stmts returns."""
    if not stmts:
        return False
    last = stmts[-1]
    if last["kind"] in ("ReturnStmt", "BreakStmt", "ContinueStmt", "UorcBack", "UorcTest"):
        return True
    if last["kind"] == "CompoundStmt":
        return returns(last.get("inner", []))
    if last["kind"] == "IfStmt" and len(last["inner"]) > 2:
        return returns([last["inner"][1]]) and returns([last["inner"][2]])
    return False


def address_taken(node, out):
    """The locals and parameters whose address a body takes: they live in the frame, in memory."""
    if node.get("kind") == "UnaryOperator" and node.get("opcode") == "&":
        inner = node["inner"][0]
        while inner.get("kind") == "ParenExpr":
            inner = inner["inner"][0]
        if inner.get("kind") == "DeclRefExpr":
            out.add(inner["referencedDecl"]["id"])
    for c in node.get("inner", []):
        if c.get("kind"):
            address_taken(c, out)
    return out


def symbol(name):
    return re.sub(r"[^A-Za-z0-9_]", "_", name)


def emit(unit, node, index=0):
    """(definition name, definition text, widths) of one function, or Refuse. widths: the result's bits, then each parameter's."""
    if node.get("variadic"):
        raise Refuse("variadic function")
    fn = Function(unit, node)
    if fn.result.kind not in ("int", "ptr", "void"):
        raise Refuse("struct or union value", "as a result")
    if len(fn.parms) > 6:
        raise Refuse("more than six arguments")
    cx = Context(fn, {}, "memory")
    fn.taken = address_taken(fn.body, set())
    for i, p in enumerate(fn.parms):
        t = unit.type(p["type"])
        if t.kind not in ("int", "ptr"):
            raise Refuse("struct or union value", "as a parameter")
        cx.env[p["id"]] = (cx.let(cut(f"r{i}", t.bits)), t)
        if p["id"] in fn.taken:   # a parameter whose address is taken is copied into the frame first
            fn.frame[p["id"]] = fn.slot(t.bits // 8)
            fn.write(("memory", lit(fn.frame[p["id"]]), t), cx.env[p["id"]][0], cx)
    body = render(cx.wrappers, fn.run([fn.body], cx.env, cx.memory), NONE)
    if fn.data:   # constant data is stored first; everything after reads the memory that holds it
        placed, memory = stores("memory", fn.data, fn.fresh)
        body = render(placed, re.sub(r"\bmemory\b", memory, body), NONE)
    name = f"k_{symbol(node['name'])}_u{index}"
    registers = "".join(f", r{i} : UInt64" for i in range(len(fn.parms)))
    callbacks = "(Map UInt64 (Fn (UInt64) (Fn (UInt64) (Fn (UInt64) (Fn (UInt64) (Fn (UInt64) (Fn (UInt64) UInt64)))))))"
    most = {}   # one entry a callee: a variadic one called with several counts is matched on the most, the rest being zeros on both sides
    for callee, count, variadic in fn.boundaries:
        most[callee] = (callee, max(count, most.get(callee, (0, 0))[1]), variadic)
    BOUNDARIES[name] = sorted(most.values())
    FRAMED[name] = bool(fn.frame)
    LOOPS[name] = len(fn.loops)
    INDIRECT[name] = fn.indirect
    imports = f", imports : {IMPORTS}" if fn.boundaries else ""
    takes = "".join(f"{g} : UInt64, " for g in sorted(fn.named))
    head = f"{takes}memory : (Map UInt64 UInt8), callbacks : {callbacks}{imports}, fuel : Nat"
    GLOBALS[name] = [(g.replace("@@UNIT@@", str(index)), *fn.named[g]) for g in sorted(fn.named)]
    text = ""
    for group in groups({n: b for n, (_, b) in fn.loops.items()}):   # callees first; a cycle is one mutual group
        for n in group:
            loose = len(group) == 1 and not re.search(re.escape(n) + CALLED, fn.loops[n][1])
            text += (f"definition{{\n  name: {n},\n  parameters: [{head}{fn.loops[n][0]}],\n  result: (Option Ran),\n  body: {fn.loops[n][1]},\n"
                     f"  axioms: [Quot.sound, propext]" + ("" if loose else ",\n  recursive_argument: fuel")
                     + (f",\n  mutual: {name}_g{groups.count}" if len(group) > 1 else "") + "\n}\n")
        groups.count += 1
    text += (f"definition{{\n  name: {name},\n  parameters: [{head}{registers}],\n"
             f"  result: (Option Ran),\n  body: {body},\n  axioms: [Quot.sound, propext]\n}}\n")
    text = (text.replace("@@NAME@@", name).replace("@@IMPORTS@@", " imports" if fn.boundaries else "")
            .replace("@@GIVES@@", "".join(" " + g for g in sorted(fn.named))).replace("@@UNIT@@", str(index)))
    return name, text, [fn.result.bits] + [cx.env[p["id"]][1].bits for p in fn.parms]


def groups(bodies):
    """The loop definitions in groups that call each other round a cycle, each group after those it calls."""
    names = list(bodies)
    calls = {n: [m for m in names if re.search(re.escape(m) + CALLED, bodies[n])] for n in names}
    index, low, stack, on, out = {}, {}, [], set(), []

    def visit(n):
        index[n] = low[n] = len(index)
        stack.append(n)
        on.add(n)
        for m in calls[n]:
            if m not in index:
                visit(m)
                low[n] = min(low[n], low[m])
            elif m in on:
                low[n] = min(low[n], index[m])
        if low[n] == index[n]:
            group = []
            while True:
                m = stack.pop()
                on.discard(m)
                group.append(m)
                if m == n:
                    break
            out.append(sorted(group, key=names.index))
    for n in names:
        if n not in index:
            visit(n)
    groups.count = 0
    return out


CALLED = r"(?:@@GIVES@@)? "   # a loop definition's name as a call writes it, before the globals are handed over
groups.count = 0


def record(unit, node, name, text, widths, index=0):
    """What the other lane's workspace.py reads about a lifted function, beside its text."""
    parms = [p for p in node.get("inner", []) if p.get("kind") == "ParmVarDecl"]
    return {"symbol": node["name"], "name": name, "unit": index, "arguments": len(parms),
            "pointers": [at for at, p in enumerate(parms) if unit.type(p["type"]).kind == "ptr"],
            "returns": widths[0], "widths": widths[1:], "internal": node.get("storageClass") == "static",
            "indirect": INDIRECT.get(name, False), "helpers": sorted(set(re.findall(r"\((k[A-Z]\w*) ", text))), "blocks": 1, "loops": LOOPS.get(name, 0),
            "notes": ["a call through a pointer; the stand-in is taken to write nothing"] if INDIRECT.get(name) else [], "calls": [], "boundaries": [list(b) for b in BOUNDARIES.get(name, [])], "imports": bool(BOUNDARIES.get(name)),
            "templates": [], "emitter": "uorc",
            "globals_own": [[g[0], g[1], g[2]] for g in GLOBALS.get(name, [])],
            "globals": [{"name": g[0], "symbol": g[1], "unit": index if g[2] else None} for g in GLOBALS.get(name, [])]}


def walk(node):
    if node.get("kind"):
        yield node
    for c in node.get("inner", []):
        yield from walk(c)


def enums_of(node, enums, constants):
    """A named enum's width by the compiler's rule for GNU C, and each constant's value, when the AST states them."""
    if node.get("kind") != "EnumDecl":
        return
    values, last, known = [], -1, True
    packed = any(c.get("kind") == "PackedAttr" for c in node.get("inner", []))
    for c in node.get("inner", []):
        if c.get("kind") != "EnumConstantDecl":
            continue
        inner = c.get("inner", [])
        stated = next((x for x in inner if x.get("kind") == "ConstantExpr" and "value" in x), None)
        if inner and stated is None:
            known = False   # an initializer clang did not fold into a value here
        elif known:
            last = int(stated["value"]) if stated else last + 1
            constants[c["id"]] = last
            values.append(last)
    if not known or packed or not values or "fixedUnderlyingType" in node or not node.get("name"):
        return
    if min(values) >= 0 and max(values) < 1 << 32:
        enums["enum " + node["name"]] = (32, False)
    elif -(1 << 31) <= min(values) and max(values) < 1 << 31:
        enums["enum " + node["name"]] = (32, True)


def see_global(globals_, node):
    """A global as the file declares it: the defining declaration wins over an earlier extern one; static once is static."""
    old = globals_.get(node["name"])
    if old is None or node.get("init") or old.get("storageClass") == "extern":
        static = "static" in (node.get("storageClass"), (old or {}).get("storageClass"))
        globals_[node["name"]] = {**node, "storageClass": "static" if static else node.get("storageClass")}


def load(compiler, flags, source, cwd, headers=False):
    """(unit, the FunctionDecl nodes with bodies) of one translation unit, read from clang under the given flags."""
    import os
    from . import signatures
    cwd = cwd or os.getcwd()
    types = signatures.Types(signatures.data_model(compiler, flags, cwd))
    places, unnamed, records, enums, constants, functions, declared, defined = signatures.Places(), {}, {}, {}, {}, [], set(), set()
    decls, globals_, referenced, everywhere, names, tagged, tags = {}, {}, set(), set(), set(), {}, {}
    main = signatures.relative(source, cwd)
    for node, raw in signatures.top_level(compiler, flags + ["-w", "-fsyntax-only", "-Xclang", "-ast-dump=json", source], cwd):
        places.see(node, raw)
        kind = node.get("kind")
        if kind == "TypedefDecl":
            t = node["type"]
            under = t.get("desugaredQualType") or t["qualType"]
            types.typedefs[node["name"]] = t["qualType"] if under == node["name"] else under
            owned = next((c.get("ownedTagDecl", {}).get("id") for c in node.get("inner", []) if c.get("ownedTagDecl")), None)
            if owned in records:
                unnamed[records[owned]] = node["name"]
                names.add(node["name"])
                tagged[node["name"]] = f"{tags[owned]} {node['name']}"
        elif signatures.probe_name(node):
            names.add(signatures.probe_name(node))
        elif kind == "RecordDecl" and not node.get("name") and node.get("_file"):
            import os
            records[node["id"]] = (os.path.basename(node["_file"]), node["_line"], node["_col"])
            tags[node["id"]] = node.get("tagUsed", "struct")
        elif kind == "EnumDecl":
            enums_of(node, enums, constants)
        elif kind == "VarDecl":
            see_global(globals_, node)
            for n in walk(node):   # an initializer may name a function or a variable the unit does not define
                if n.get("kind") == "DeclRefExpr" and n.get("referencedDecl", {}).get("kind") in ("FunctionDecl", "VarDecl"):
                    referenced.add(n["referencedDecl"]["name"])
        elif kind == "FunctionDecl" and not node.get("isImplicit"):
            if signatures.relative(node["_file"], cwd) == main or node["name"] not in decls:
                decls[node["name"]] = node
            if any(c.get("kind") == "AliasAttr" for c in node.get("inner", [])):
                defined.add(node["name"])   # another name of a function defined here: no body of its own, and none missing
                continue
            if not any(c.get("kind") == "CompoundStmt" for c in node.get("inner", [])):
                everywhere.add(node["name"])
                if signatures.relative(node["_file"], cwd) == main:
                    declared.add(node["name"])
                continue
            defined.add(node["name"])
            for n in walk(node):   # what any body in the unit names: the harness must link each one it does not define
                if n.get("kind") == "DeclRefExpr" and n.get("referencedDecl", {}).get("kind") in ("FunctionDecl", "VarDecl"):
                    referenced.add(n["referencedDecl"]["name"])
            if headers or signatures.relative(node["_file"], cwd) == main:
                functions.append(node)
    unit = Unit(types, signatures.record_layouts(compiler, flags, source, cwd, names, types, unnamed, tagged), enums, constants)
    unit.globals = globals_
    unit.decls = decls   # each function's declaration as the file sees it: what a recorder of calls needs to stand in for it
    unit.absent = declared - defined   # declared in the file itself and given no body anywhere in the unit
    unit.referenced = referenced   # functions and variables some body in the unit names
    unit.declared_only = everywhere - defined   # functions declared anywhere in the unit, its headers too, with no body
    return unit, functions
