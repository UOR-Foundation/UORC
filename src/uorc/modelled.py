"""The second emitter: a C function as a definition over the shared model of memory.

`lift.py` writes a function over CInt, a Nat below 2^N, which the prover can decide on but which
has no memory. This emitter writes the same function over the model the lifter of compiled code
uses (hologram-compute, vv/kernel/modelled-lift/prelude.lex), so one model serves both lanes:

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
        self.enums, self.constants = ({} if enums is None else enums), ({} if constants is None else constants)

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
        self.result = unit.type(unit.types.result(node["type"]["qualType"])["c_type"])
        self.size, self.boundaries = 0, set()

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
            raise Refuse("call through a pointer")
        name = f["referencedDecl"]["name"]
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
                raise Refuse("address of an object", "the address of a local")
            return where[1], t
        if op in ("++", "--"):
            raise Refuse("node: UnaryOperator " + op, "an increment used as a value")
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
        if op in ("=", ","):
            raise Refuse("comma expression" if op == "," else "node: assignment as a value")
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
            if ref["id"] not in cx.env:
                raise Refuse("global variable")
            return "local", ref["id"], t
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
        return cx.some(f"(kLoad{t.bits // 8} {cx.memory} {at})"), t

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

    def effect(self, e, cx):
        """An expression statement: an assignment, an increment, or a value thrown away."""
        kind = e["kind"]
        if kind == "ParenExpr":
            return self.effect(e["inner"][0], cx)
        if kind == "BinaryOperator" and e["opcode"] == "=":
            where = self.place(e["inner"][0], cx)
            term, _ = self.expr(e["inner"][1], cx)
            return self.write(where, term, cx)
        if kind == "CompoundAssignOperator":
            where, op = self.place(e["inner"][0], cx), e["opcode"][:-1]
            (old, t), (b, tb) = self.read(where, cx), self.expr(e["inner"][1], cx)
            if t.kind == "ptr":
                if op not in ("+", "-") or t.to is None:
                    raise Refuse("node: CompoundAssignOperator", "on a pointer")
                step = self.scaled(b, tb, self.unit.type(t.to), cx)
                return self.write(where, f"({'kAdd' if op == '+' else 'kSub'} {old} {step})", cx)
            mid = self.unit.type(e["computeResultType"])
            if mid.kind != "int" or tb.kind != "int":
                raise Refuse("node: CompoundAssignOperator", "on other than integers")
            value = self.arithmetic(op, self.convert(old, t, mid), b, mid, tb, e["inner"][1], cx)
            return self.write(where, self.convert(value, mid, t), cx)
        if kind == "UnaryOperator" and e["opcode"] in ("++", "--"):
            where = self.place(e["inner"][0], cx)
            old, t = self.read(where, cx)
            step = lit(1) if t.kind == "int" else lit(self.unit.size(self.unit.type(t.to))) if t.to else None
            if step is None:
                raise Refuse("pointer arithmetic on a function pointer")
            return self.write(where, cut(f"({'kAdd' if e['opcode'] == '++' else 'kSub'} {old} {step})", t.bits), cx)
        self.expr(e, cx)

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
            return self.run(s.get("inner", []) + rest, env, memory)
        if kind == "NullStmt":
            return self.run(rest, env, memory)
        if kind == "ReturnStmt":
            if not s.get("inner"):
                return self.done(memory, lit(0))
            term, t = self.expr(s["inner"][0], cx)
            return close(self.done(cx.memory, term if t.kind != "void" else lit(0)))
        if kind == "DeclStmt":
            for d in s.get("inner", []):
                if d["kind"] != "VarDecl":
                    continue   # a type declared in a body
                if d.get("storageClass") in ("static", "extern"):
                    raise Refuse("static or extern local")
                t = self.unit.type(d["type"])
                if t.kind not in ("int", "ptr"):
                    raise Refuse("struct or union value" if t.kind == "rec" else "array local", "a local held in memory")
                init = next((c for c in d.get("inner", []) if not c.get("kind", "").endswith("Attr")), None) if d.get("init") else None
                cx.env = {**cx.env, d["id"]: ((cx.let(self.expr(init, cx)[0]) if init else None), t)}
            return close(self.run(rest, cx.env, cx.memory))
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
        if kind in ("ForStmt", "WhileStmt", "DoStmt", "BreakStmt", "ContinueStmt"):
            raise Refuse("loop")
        if kind in ("SwitchStmt", "CaseStmt", "DefaultStmt"):
            raise Refuse("switch")
        if kind in ("GotoStmt", "LabelStmt", "IndirectGotoStmt"):
            raise Refuse("goto")
        if kind in ("GCCAsmStmt", "MSAsmStmt"):
            raise Refuse("inline assembly")
        self.effect(s, cx)
        return close(self.run(rest, cx.env, cx.memory))


def returns(stmts):
    """True when every path of stmts returns."""
    if not stmts:
        return False
    last = stmts[-1]
    if last["kind"] == "ReturnStmt":
        return True
    if last["kind"] == "CompoundStmt":
        return returns(last.get("inner", []))
    if last["kind"] == "IfStmt" and len(last["inner"]) > 2:
        return returns([last["inner"][1]]) and returns([last["inner"][2]])
    return False


def address_taken(node, out):
    """The locals whose address a body takes: they live in memory, which this emitter does not give them."""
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
    cx, taken = Context(fn, {}, "memory"), address_taken(fn.body, set())
    for i, p in enumerate(fn.parms):
        t = unit.type(p["type"])
        if t.kind not in ("int", "ptr"):
            raise Refuse("struct or union value", "as a parameter")
        if p["id"] in taken:
            raise Refuse("address of an object", "the address of a parameter")
        cx.env[p["id"]] = (cx.let(cut(f"r{i}", t.bits)), t)
    for n in walk(fn.body):
        if n["kind"] == "VarDecl" and n["id"] in taken:
            raise Refuse("address of an object", "the address of a local")
    body = render(cx.wrappers, fn.run([fn.body], cx.env, "memory"), NONE)
    name = f"k_{symbol(node['name'])}_u{index}"
    registers = "".join(f", r{i} : UInt64" for i in range(len(fn.parms)))
    callbacks = "(Map UInt64 (Fn (UInt64) (Fn (UInt64) (Fn (UInt64) (Fn (UInt64) (Fn (UInt64) (Fn (UInt64) UInt64)))))))"
    BOUNDARIES[name] = sorted(fn.boundaries)
    imports = f", imports : {IMPORTS}" if fn.boundaries else ""
    text = (f"definition{{\n  name: {name},\n  parameters: [memory : (Map UInt64 UInt8), callbacks : {callbacks}{imports}, fuel : Nat{registers}],\n"
            f"  result: (Option Ran),\n  body: {body},\n  axioms: [Quot.sound, propext]\n}}\n")
    return name, text, [fn.result.bits] + [cx.env[p["id"]][1].bits for p in fn.parms]


def record(unit, node, name, text, widths, index=0):
    """What the other lane's workspace.py reads about a lifted function, beside its text."""
    parms = [p for p in node.get("inner", []) if p.get("kind") == "ParmVarDecl"]
    return {"symbol": node["name"], "name": name, "unit": index, "arguments": len(parms),
            "pointers": [at for at, p in enumerate(parms) if unit.type(p["type"]).kind == "ptr"],
            "returns": widths[0], "widths": widths[1:], "internal": node.get("storageClass") == "static",
            "indirect": False, "helpers": sorted(set(re.findall(r"\((k[A-Z]\w*) ", text))), "blocks": 1, "loops": 0,
            "notes": [], "calls": [], "boundaries": [list(b) for b in BOUNDARIES.get(name, [])], "imports": bool(BOUNDARIES.get(name)),
            "templates": [], "emitter": "uorc"}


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


def load(compiler, flags, source, cwd, headers=False):
    """(unit, the FunctionDecl nodes with bodies) of one translation unit, read from clang under the given flags."""
    import os
    from . import signatures
    cwd = cwd or os.getcwd()
    types = signatures.Types(signatures.data_model(compiler, flags, cwd))
    places, unnamed, records, enums, constants, functions, declared, defined = signatures.Places(), {}, {}, {}, {}, [], set(), set()
    decls = {}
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
        elif kind == "RecordDecl" and not node.get("name") and node.get("_file"):
            import os
            records[node["id"]] = (os.path.basename(node["_file"]), node["_line"], node["_col"])
        elif kind == "EnumDecl":
            enums_of(node, enums, constants)
        elif kind == "FunctionDecl" and not node.get("isImplicit"):
            if signatures.relative(node["_file"], cwd) == main or node["name"] not in decls:
                decls[node["name"]] = node
            if not any(c.get("kind") == "CompoundStmt" for c in node.get("inner", [])):
                if signatures.relative(node["_file"], cwd) == main:
                    declared.add(node["name"])
                continue
            defined.add(node["name"])
            if headers or signatures.relative(node["_file"], cwd) == main:
                functions.append(node)
    text = signatures.run(compiler, flags + ["-w", "-fsyntax-only", "-Xclang", "-fdump-record-layouts-complete", source], cwd)
    unit = Unit(types, signatures.layouts(text, types, unnamed), enums, constants)
    unit.decls = decls   # each function's declaration as the file sees it: what a recorder of calls needs to stand in for it
    unit.absent = declared - defined   # declared in the file itself and given no body anywhere in the unit
    return unit, functions
