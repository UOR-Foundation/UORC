"""Lift C functions into LexLean: route, admit or refuse.

The lift reads clang's AST of each translation unit (`-ast-dump=json`), in which every implicit
conversion C makes is already an explicit node with its type, so the integer promotions and the
usual arithmetic conversions are read, never re-derived. Every function is routed to exactly one row:
  lifted    translated into a LexLean definition over the CInt model, with vectors the compiled original answered
  residue   inside the language, but a construct, type or form the lift does not read yet
  foreign   machine code or a function with no C body in the translation unit (inline assembly, a library call)
  effect    touches what is outside its own values (memory through a pointer, a global, a device register)
A refusal is never a default: each row names its cause, and the ranked causes are the work queue.

The dialect and the data model are declared, not assumed: GNU C11 with -fwrapv and
-fno-strict-aliasing for x86_64-linux-gnu (LP64, char signed), as the Linux kernel is built. A C
integer of N bits is a Nat below 2^N, its two's complement pattern; signedness lives in the operator
the lift picks. The lift reads functions whose parameters and result are integers of at most 64 bits,
and bodies of declarations, assignments, compound assignments, ++ and -- statements, if/else and
return over:
  + - * and unary - ~ !, wrapping at the width
  / and % by a literal that is neither zero nor, when signed, minus one
  << and >> by a literal count below the width (>> of a signed value keeps the sign, as clang does)
  & | ^, comparisons, && || and ?: (every admitted expression is total and free of effects)
  casts between integer types, and calls of other lifted functions of the same translation unit
"""
from __future__ import annotations

import json
import os
import pathlib
import random
import re
import subprocess

TARGET = "x86_64-linux-gnu"
DIALECT = ["--target=" + TARGET, "-std=gnu11", "-fwrapv", "-fno-strict-aliasing"]

# The declared data model. The harness asserts it against the compiler that answers the vectors.
INT_TYPES = {"_Bool": (8, False), "char": (8, True), "signed char": (8, True), "unsigned char": (8, False),
             "short": (16, True), "unsigned short": (16, False), "int": (32, True), "unsigned int": (32, False),
             "long": (64, True), "unsigned long": (64, False), "long long": (64, True), "unsigned long long": (64, False)}
UNSIGNED = {8: "unsigned char", 16: "unsigned short", 32: "unsigned int", 64: "unsigned long"}
MODEL_ASSERT = ("_Static_assert(sizeof(short) == 2 && sizeof(int) == 4 && sizeof(long) == 8 && sizeof(long long) == 8 "
                "&& (char)-1 < 0 && (-1 >> 1) == -1, \"uorc: not the declared data model\");")


class Refuse(Exception):
    def __init__(self, reason, detail):
        super().__init__(detail)
        self.reason, self.detail = reason, detail


class Ty:
    def __init__(self, name, bits, signed):
        self.name, self.bits, self.signed, self.boolean = name, bits, signed, name == "_Bool"
        self.m, self.h = 2 ** bits, 2 ** (bits - 1)

    def __eq__(self, other):
        return (self.bits, self.signed, self.boolean) == (other.bits, other.signed, other.boolean)


TYPEDEFS = {}


def type_of(t):
    """The integer type a clang type names, or the refusal that says why it is not one."""
    s = t.get("desugaredQualType") or t["qualType"]
    s = " ".join(w for w in s.split() if w not in ("const", "volatile", "register", "restrict"))
    seen = set()
    while s in TYPEDEFS and s not in seen:
        seen.add(s)
        s = " ".join(w for w in TYPEDEFS[s].split() if w not in ("const", "volatile"))
    if s in INT_TYPES:
        return Ty(s, *INT_TYPES[s])
    if "*" in s or "[" in s:
        raise Refuse("memory", "Memory effect: a pointer value")
    if s in ("float", "double", "long double") or "_Complex" in s:
        raise Refuse("float", f"float outside the lift: {s}")
    if "__int128" in s:
        raise Refuse("type", "type outside the lift: an integer over 64 bits")
    if s.startswith(("struct ", "union ")):
        raise Refuse("type", f"type outside the lift: a {s.split()[0]} as a value")
    if s.startswith("enum "):
        raise Refuse("type", "type outside the lift: an enum")
    if s == "void":
        raise Refuse("signature", "signature outside the lift: returns no value")
    raise Refuse("type", f"type outside the lift: {s}")


def ident(rel, name, used):
    base = re.sub(r"_+", "_", re.sub(r"[^A-Za-z0-9]", "_", f"c_{rel}_{name}").strip("_"))
    out, i = base, 2
    while out in used:
        out, i = f"{base}_{i}", i + 1
    used.add(out)
    return out


class Fn:
    def __init__(self, rel, node):
        self.rel, self.node, self.name = rel, node, node["name"]
        self.parms = [n for n in node.get("inner", []) if n["kind"] == "ParmVarDecl"]
        self.body_node = next(n for n in node["inner"] if n["kind"] == "CompoundStmt")
        self.signature = node["type"]["qualType"]
        self.params, self.ptypes, self.rtype, self.lex, self.body = [], [], None, None, None
        self.callees, self.vectors = set(), []


# ---------------------------------------------------------------- the AST


def walk(node):
    """Every node below node. clang prints an absent child as an empty object; it is not a node."""
    if "kind" in node:
        yield node
    for child in node.get("inner", []):
        yield from walk(child)


def stamp_lines(node, state):
    """clang prints a line only where it changes; carry it, in print order, onto every function."""
    for key, value in list(node.items()):
        if key == "line":
            state[0] = value
        elif isinstance(value, dict):
            stamp_lines(value, state)
            if key == "loc" and node.get("kind") == "FunctionDecl":
                node["_line"] = state[0]
                node["_included"] = any("includedFrom" in v for v in (value, value.get("spellingLoc", {}), value.get("expansionLoc", {})))
        elif isinstance(value, list):
            for item in value:
                if isinstance(item, dict):
                    stamp_lines(item, state)


def question(rel, node):
    """What a function's kappa names: its file, its name and its AST, without addresses and positions."""
    def strip(x):
        if isinstance(x, dict):
            return {k: strip(v) for k, v in x.items() if k not in ("loc", "range", "_line", "_included", "isUsed", "isReferenced")
                    and not (isinstance(v, str) and re.fullmatch(r"0x[0-9a-f]+", v))}
        if isinstance(x, list):
            return [strip(v) for v in x]
        return x
    return f"{rel}::{node['name']}\n" + json.dumps(strip(node), sort_keys=True, separators=(",", ":"))


def callee_of(call):
    f = call["inner"][0]
    while f["kind"] in ("ImplicitCastExpr", "ParenExpr"):
        f = f["inner"][0]
    if f["kind"] == "DeclRefExpr" and f["referencedDecl"]["kind"] == "FunctionDecl":
        return f["referencedDecl"]["name"]
    return None


def route(fn, bodies):
    """The foreign or effect verdict of a function, read before any translation; None when it has neither."""
    node = fn.node
    local = {n["id"] for n in walk(node) if n["kind"] in ("ParmVarDecl", "VarDecl")}
    foreign, effect = [], []
    for n in walk(node):
        kind = n["kind"]
        if kind in ("GCCAsmStmt", "MSAsmStmt"):
            foreign.append("inline assembly, machine code with no C body")
        elif kind == "CallExpr":
            name = callee_of(n)
            if name is None:
                effect.append("Memory effect: a call through a pointer")
            elif name not in bodies:
                foreign.append(f"calls {name}, a function with no C body in this translation unit")
        elif kind in ("ParmVarDecl", "VarDecl") or (kind == "FunctionDecl" and n is node):
            t = n["type"].get("desugaredQualType") or n["type"]["qualType"]
            if kind == "FunctionDecl":
                t = t.split("(")[0]
            if "volatile" in t.split():
                effect.append("Device effect: a volatile object")
            elif "*" in t or "[" in t:
                effect.append("Memory effect: a pointer " + ("parameter" if kind == "ParmVarDecl" else "result" if kind == "FunctionDecl" else "local"))
            elif kind == "VarDecl" and n.get("storageClass") in ("static", "extern"):
                effect.append("State effect: a static or extern local")
        elif kind == "ArraySubscriptExpr" or (kind == "MemberExpr" and n.get("isArrow")) or (kind == "UnaryOperator" and n.get("opcode") in ("*", "&")):
            effect.append("Memory effect: reads or writes through a pointer")
        elif kind == "DeclRefExpr" and n["referencedDecl"]["kind"] == "VarDecl" and n["referencedDecl"]["id"] not in local:
            effect.append("State effect: a global variable")
    if foreign:
        return {"kind": "foreign", "detail": foreign[0]}
    if effect:
        return {"kind": "effect", "effect": sorted(effect)[0]}
    return None


# ---------------------------------------------------------------- the lift


def literal(node, ty):
    """The value of an integer constant expression as a pattern of ty, or None when node is not one."""
    kind = node["kind"]
    if kind in ("ParenExpr", "ConstantExpr", "ImplicitCastExpr", "CStyleCastExpr"):
        if kind.endswith("CastExpr") and node.get("castKind") not in ("IntegralCast", "NoOp"):
            return None
        return literal(node["inner"][0], ty)
    if kind == "IntegerLiteral":
        return int(node["value"]) % ty.m
    if kind == "UnaryOperator" and node["opcode"] == "-":
        v = literal(node["inner"][0], ty)
        return None if v is None else (-v) % ty.m
    return None


class Lifter:
    boundary = False   # the register of a large project takes a direct call as a boundary: see census.py

    def __init__(self, fn, lifted):
        self.fn, self.lifted = fn, lifted

    @staticmethod
    def nat(x):
        text, ty, is_bool = x
        return f"(if {text} then 1 else 0)" if is_bool else text

    @staticmethod
    def truth(x):
        text, ty, is_bool = x
        return text if is_bool else f"(not ({text} =? 0))"

    def convert(self, x, dst):
        """An integer conversion: the value kept when dst holds it, its pattern cut or sign-extended when not."""
        text, src, is_bool = x
        if dst.boolean:
            return self.truth(x), dst, True
        if is_bool or src.boolean:
            return text, dst, is_bool
        if dst.bits < src.bits:
            return f"(CInt::wrap {dst.m} {text})", dst, False
        if dst.bits > src.bits and src.signed:
            return f"(CInt::sext {src.h} {dst.m - src.m} {text})", dst, False
        return text, dst, False

    def binary(self, op, ty, a, b, bnode):
        """a op b at ty, both already converted to it (the count of a shift keeps its own type)."""
        if op in ("+", "-", "*"):
            return f"(CInt::{ {'+': 'add', '-': 'sub', '*': 'mul'}[op]} {ty.m} {a} {b})"
        if op in ("/", "%"):
            d = literal(bnode, ty)
            if d is None or d == 0:
                raise Refuse("form", f"form outside the lift: {op} by a value that may be zero, which is undefined")
            if ty.signed and d == ty.m - 1:
                raise Refuse("form", f"form outside the lift: {op} by minus one, undefined at the least value")
            if ty.signed:
                return f"(CInt::{'sdiv' if op == '/' else 'srem'} {ty.h} {ty.m} {a} {b})"
            return f"(prim {'quotient' if op == '/' else 'remainder'} {a} {b} 0 : Nat)"
        if op in ("<<", ">>"):
            k = literal(bnode, Ty("unsigned long", 64, False))
            if k is None or k >= ty.bits:
                raise Refuse("form", f"form outside the lift: {op} by a count that may reach the width, which is undefined")
            if op == "<<":
                return f"(CInt::wrap {ty.m} (prim multiply {a} {2 ** k} : Nat))"
            if ty.signed:
                return f"(CInt::sar {ty.h} {ty.m} {2 ** k} {a})"
            return f"(prim quotient {a} {2 ** k} 0 : Nat)"
        if op in ("&", "|", "^"):
            return f"(CInt::{ {'&': 'band', '|': 'bor', '^': 'bxor'}[op]} {ty.bits} {a} {b})"
        raise Refuse("form", f"form outside the lift: operator {op}")

    def expr(self, e, env):
        """Translate e under env (declaration id -> LexLean text). Returns (text, type, is a LexLean Bool)."""
        kind = e["kind"]
        if kind in ("ParenExpr", "ConstantExpr"):
            return self.expr(e["inner"][0], env)
        ty = type_of(e["type"])
        if kind == "IntegerLiteral":
            return str(int(e["value"]) % ty.m), ty, False
        if kind == "CharacterLiteral":
            return str(int(e["value"]) % ty.m), ty, False
        if kind == "DeclRefExpr":
            ref = e["referencedDecl"]
            if ref["kind"] == "EnumConstantDecl":
                raise Refuse("type", "type outside the lift: an enum")
            if ref["id"] not in env:
                raise Refuse("name", f"name outside the lift: {ref.get('name', '?')}")
            if env[ref["id"]] is None:
                raise Refuse("form", "form outside the lift: reads a local before it is set, which is undefined")
            return env[ref["id"]], ty, False
        if kind in ("ImplicitCastExpr", "CStyleCastExpr"):
            cast = e["castKind"]
            inner = self.expr(e["inner"][0], env)
            if cast in ("LValueToRValue", "NoOp"):
                return inner
            if cast in ("IntegralCast", "IntegralToBoolean"):
                return self.convert(inner, ty)
            raise Refuse("form", f"form outside the lift: the conversion {cast}")
        if kind == "UnaryOperator":
            op = e["opcode"]
            if op in ("++", "--"):
                raise Refuse("form", f"form outside the lift: {op} inside an expression")
            a = self.expr(e["inner"][0], env)
            if op == "!":
                return f"(not {self.truth(a)})", ty, True
            if op == "+":
                return self.nat(a), ty, False
            if op == "-":
                return f"(CInt::neg {ty.m} {self.nat(a)})", ty, False
            if op == "~":
                return f"(CInt::bnot {ty.m} {self.nat(a)})", ty, False
            raise Refuse("form", f"form outside the lift: unary {op}")
        if kind == "BinaryOperator":
            op = e["opcode"]
            if op == "=" or op == ",":
                raise Refuse("form", f"form outside the lift: {'an assignment' if op == '=' else 'a comma'} inside an expression")
            a, b = self.expr(e["inner"][0], env), self.expr(e["inner"][1], env)
            if op in ("&&", "||"):
                return f"({self.truth(a)} {op} {self.truth(b)})", ty, True
            if op in ("==", "!=", "<", ">", "<=", ">="):
                t = a[1]
                if not t == b[1]:
                    raise Refuse("type", "type outside the lift: a comparison clang left unconverted")
                x, y = self.nat(a), self.nat(b)
                lt = (lambda p, q: f"(CInt::slt {t.h} {t.m} {p} {q})") if t.signed else (lambda p, q: f"({p} <? {q})")
                text = {"==": f"({x} =? {y})", "!=": f"(not ({x} =? {y}))", "<": lt(x, y), ">": lt(y, x),
                        "<=": f"(not {lt(y, x)})", ">=": f"(not {lt(x, y)})"}[op]
                return text, ty, True
            if not a[1] == ty or (op not in ("<<", ">>") and not b[1] == ty):
                raise Refuse("type", "type outside the lift: an operand clang left unconverted")
            return self.binary(op, ty, self.nat(a), self.nat(b), e["inner"][1]), ty, False
        if kind == "ConditionalOperator":
            c, a, b = (self.expr(x, env) for x in e["inner"])
            if a[2] and b[2]:
                return f"(if {self.truth(c)} then {a[0]} else {b[0]})", ty, True
            return f"(if {self.truth(c)} then {self.nat(a)} else {self.nat(b)})", ty, False
        if kind == "CallExpr":
            name = callee_of(e)
            if name == self.fn.name:
                raise Refuse("call", "call outside the lift: a call of the function itself, whose measure is not derived")
            if name not in self.lifted and self.boundary and name is not None:
                return f"(boundary_{name} {' '.join(self.nat(self.expr(x, env)) for x in e['inner'][1:])})", ty, False
            if name not in self.lifted:
                raise Refuse("call", "call outside the lift: a callee was refused")
            args = [self.nat(self.expr(x, env)) for x in e["inner"][1:]]
            g = self.lifted[name]
            if len(args) != len(g.params):
                raise Refuse("call", "call outside the lift: a call with other than the declared arguments")
            self.fn.callees.add(name)
            return (f"({g.lex} {' '.join(args)})" if args else f"({g.lex})"), ty, False
        raise Refuse("form", f"form outside the lift: {kind}")

    def target(self, node, env):
        while node["kind"] == "ParenExpr":
            node = node["inner"][0]
        if node["kind"] != "DeclRefExpr" or node["referencedDecl"]["id"] not in env:
            raise Refuse("form", "form outside the lift: assignment to other than one local")
        return node["referencedDecl"]["id"], type_of(node["type"])

    def block(self, stmts, env):
        """The value of running stmts under env: every path must end in a return."""
        if not stmts:
            raise Refuse("form", "form outside the lift: a path that ends without a return")
        s, rest = stmts[0], stmts[1:]
        kind = s["kind"]
        if kind == "CompoundStmt":
            return self.block(s.get("inner", []) + rest, env)
        if kind == "NullStmt":
            return self.block(rest, env)
        if kind == "ReturnStmt":
            if not s.get("inner"):
                raise Refuse("signature", "signature outside the lift: returns no value")
            return self.nat(self.expr(s["inner"][0], env))
        if kind == "DeclStmt":
            env = dict(env)
            for d in s["inner"]:
                if d["kind"] != "VarDecl":
                    raise Refuse("form", f"form outside the lift: a local {d['kind']}")
                type_of(d["type"])
                env[d["id"]] = self.nat(self.expr(d["inner"][0], env)) if d.get("init") else None
            return self.block(rest, env)
        if kind == "BinaryOperator" and s["opcode"] == "=":
            key, _ = self.target(s["inner"][0], env)
            return self.block(rest, {**env, key: self.nat(self.expr(s["inner"][1], env))})
        if kind == "CompoundAssignOperator":
            key, lty = self.target(s["inner"][0], env)
            if env[key] is None:
                raise Refuse("form", "form outside the lift: reads a local before it is set, which is undefined")
            left, at = type_of(s["computeLHSType"]), type_of(s["computeResultType"])
            a = self.nat(self.convert((env[key], lty, False), left))
            if not left == at:
                raise Refuse("type", "type outside the lift: a compound assignment computed at two types")
            b = self.nat(self.expr(s["inner"][1], env))
            value = self.binary(s["opcode"][:-1], at, a, b, s["inner"][1])
            return self.block(rest, {**env, key: self.nat(self.convert((value, at, False), lty))})
        if kind == "UnaryOperator" and s["opcode"] in ("++", "--"):
            key, lty = self.target(s["inner"][0], env)
            if env[key] is None or lty.boolean:
                raise Refuse("form", f"form outside the lift: {s['opcode']} of a local that is unset or a _Bool")
            return self.block(rest, {**env, key: f"(CInt::{'add' if s['opcode'] == '++' else 'sub'} {lty.m} {env[key]} 1)"})
        if kind == "IfStmt":
            parts = s["inner"]
            if len(parts) != (3 if s.get("hasElse") else 2):
                raise Refuse("form", "form outside the lift: an if with a declaration")
            c = self.truth(self.expr(parts[0], env))
            then, other = [parts[1]], ([parts[2]] if s.get("hasElse") else [])
            a = self.block(then if ends(then) else then + rest, env)
            b = self.block(other if ends(other) else other + rest, env)
            return f"(if {c} then {a} else {b})"
        loops = {"ForStmt": "for loop", "WhileStmt": "while loop", "DoStmt": "do loop", "SwitchStmt": "switch",
                 "GotoStmt": "goto", "LabelStmt": "label", "BreakStmt": "break", "ContinueStmt": "continue"}
        if kind in loops:
            raise Refuse("form", f"form outside the lift: {loops[kind]}")
        raise Refuse("form", f"form outside the lift: {kind} as a statement")


def ends(stmts):
    """True when every path of stmts returns, so the statements after an if are not reached."""
    if not stmts:
        return False
    last = stmts[-1]
    if last["kind"] == "ReturnStmt":
        return True
    if last["kind"] == "CompoundStmt":
        return ends(last.get("inner", []))
    if last["kind"] == "IfStmt" and last.get("hasElse"):
        return ends([last["inner"][1]]) and ends([last["inner"][2]])
    return False


def translate(fn, lifted, used):
    node = fn.node
    if node.get("variadic"):
        raise Refuse("signature", "signature outside the lift: a variadic function")
    fn.rtype = type_of({"qualType": fn.signature.split("(")[0].strip()})
    fn.ptypes = [type_of(p["type"]) for p in fn.parms]
    fn.params = [f"a_{re.sub(r'[^A-Za-z0-9]', '_', p.get('name') or str(i))}" for i, p in enumerate(fn.parms)]
    fn.callees = set()
    body = Lifter(fn, lifted).block([fn.body_node], {p["id"]: name for p, name in zip(fn.parms, fn.params)})
    fn.lex = fn.lex or ident(fn.rel, fn.name, used)
    fn.body = body


# ---------------------------------------------------------------- the compiled original


def shell(script, stdin, cwd=None):
    """Run a POSIX shell script with clang on its path: natively, or inside WSL on Windows."""
    prefix = ["wsl", "-e", "sh", "-c"] if os.name == "nt" and not os.environ.get("UORC_CLANG") else ["sh", "-c"]
    return subprocess.run(prefix + [script], input=stdin, capture_output=True, cwd=cwd)


def clang():
    return os.environ.get("UORC_CLANG", "clang")


def ast_of(source: bytes):
    r = shell(f"{clang()} {' '.join(DIALECT)} -x c - -fsyntax-only -Xclang -ast-dump=json", source)
    if r.returncode != 0:
        raise Refuse("parse", "parse: " + (r.stderr.decode(errors="replace").strip().splitlines() or ["clang refused the file"])[0][:120])
    return json.loads(r.stdout)


def samples(fn, n):
    """Inputs chosen to tell parameters and boundaries apart: one round of equal values, then distinct values in
    every order of the parameters (a swap of two shows), then each type's ends rotated across the parameters
    (no two neighbours equal), then spread values."""
    import itertools
    rnd = random.Random(seed_of(fn.rel, fn.name))
    k = len(fn.ptypes)

    def fit(v, t):
        return v % 2 if t.boolean else v % t.m
    out, seen = [], set()

    def add(args):
        args = tuple(fit(v, t) for v, t in zip(args, fn.ptypes))
        if args not in seen and len(out) < n:
            seen.add(args)
            out.append(args)
    add([3] * k)
    for order in itertools.islice(itertools.permutations(range(k)), 6):
        add([5 + 2 * order[i] for i in range(k)])
    for r in range(8):
        add([[0, t.m - 1, 1, t.h, t.h - 1, 2, t.m - 2, t.h + 1][(r + 3 * i) % 8] for i, t in enumerate(fn.ptypes)])
    while len(out) < n and len(seen) < n * 8:
        seen.add(len(seen))
        add([rnd.choice([7, 10, 100, 255, 256, 65535, 65536, t.m - 7, t.m - 100, rnd.randrange(t.m), rnd.randrange(t.m)]) for t in fn.ptypes])
    return out


def run_original(source: bytes, fns, vectors):
    """Compile the file as it stands, with a driver that calls each function on each input; read back each answer's pattern."""
    lines, plan = [], []
    for fn in fns:
        for args in samples(fn, vectors):
            call = fn.name + "(" + ", ".join("(%s)%dULL" % (p["type"]["qualType"], a) for p, a in zip(fn.parms, args)) + ")"
            lines.append(f"\tprintf(\"%llu\\n\", (unsigned long long)({UNSIGNED[fn.rtype.bits]})({call}));")
            plan.append((fn, args))
    harness = (b"#define main uorc_original_main\n#line 1 \"original.c\"\n" + source + b"\n#undef main\n"
               + f"int printf(const char *, ...);\n{MODEL_ASSERT}\nint main(void)\n{{\n".encode() + "\n".join(lines).encode() + b"\n\treturn 0;\n}\n")
    script = (f"f=$(mktemp) && {clang()} {' '.join(DIALECT)} -O2 -w -x c - -o \"$f\" && \"$f\"; r=$?; rm -f \"$f\"; exit $r")
    r = shell(script, harness)
    answers = r.stdout.decode().split()
    if r.returncode != 0 or len(answers) != len(plan):
        return None
    for (fn, args), answer in zip(plan, answers):
        fn.vectors.append((args, int(answer)))
    return True


# ---------------------------------------------------------------- driver


def lift_tree(root, vectors=12):
    """Route and lift every function of every C file under root. Returns (rows, lifted functions in definition order)."""
    root = pathlib.Path(root)
    files = [root] if root.is_file() else sorted(p for p in root.rglob("*.c") if ".git" not in p.parts)
    used, rows, lifted_all = set(), [], []
    for path in files:
        rel = path.name if root.is_file() else path.relative_to(root).as_posix()
        source = path.read_bytes().replace(b"\r\n", b"\n")
        try:
            tree = ast_of(source)
        except Refuse as r:
            rows.append({"kind": "residue", "function": rel, "source": rel, "reason": r.reason, "detail": r.detail, "question": rel})
            continue
        stamp_lines(tree, [1])
        TYPEDEFS.clear()
        TYPEDEFS.update({n["name"]: n["type"].get("desugaredQualType") or n["type"]["qualType"]
                         for n in tree.get("inner", []) if n["kind"] == "TypedefDecl" and not n.get("isImplicit")})
        decls = [n for n in tree.get("inner", []) if n["kind"] == "FunctionDecl" and not n.get("isImplicit")]
        fns = [Fn(rel, n) for n in decls if not n["_included"] and any(c["kind"] == "CompoundStmt" for c in n.get("inner", []))]
        bodies = {n["name"] for n in decls if any(c["kind"] == "CompoundStmt" for c in n.get("inner", []))}
        lifted, verdict = {}, {}
        for fn in fns:
            v = route(fn, bodies)
            if v:
                verdict[fn] = v
        pending = [fn for fn in fns if fn not in verdict]
        progress = True
        while progress:
            progress = False
            for fn in list(pending):
                try:
                    translate(fn, lifted, used)
                    lifted[fn.name] = fn
                    pending.remove(fn)
                    verdict.pop(fn, None)
                    progress = True
                except Refuse as r:
                    if r.reason == "memory":
                        verdict[fn] = {"kind": "effect", "effect": r.detail}
                    else:
                        verdict[fn] = {"kind": "residue", "reason": r.reason, "detail": r.detail}
        order = topo(lifted)
        if order and run_original(source, order, vectors) is None:
            for fn in order:
                verdict[fn] = {"kind": "residue", "reason": "vectors", "detail": "vectors: the original did not compile and run under the declared dialect and data model"}
            order = []
        for fn in order:
            verdict[fn] = {"kind": "lifted", "definition": f"Lifted::{fn.lex}", "signature": fn.signature, "vectors": len(fn.vectors)}
        for fn in fns:
            rows.append({"function": f"{rel}::{fn.name}", "source": f"{rel}:{fn.node['_line']}", "question": question(rel, fn.node), **verdict[fn]})
        lifted_all.extend(order)
    return rows, lifted_all


def seed_of(rel, name):
    h = 0
    for ch in f"{rel}::{name}":
        h = (h * 131 + ord(ch)) % (2 ** 31)
    return h


def topo(lifted):
    done, order = set(), []

    def go(fn):
        if fn.name in done:
            return
        done.add(fn.name)
        for c in sorted(fn.callees):
            go(lifted[c])
        order.append(fn)
    for key in sorted(lifted):
        go(lifted[key])
    return order


def render(fns, module="Lifted", title="Text application model"):
    """The LexLean module of the lifted functions, with one theorem per answer of the compiled original."""
    head = ["\\begin{lexlean}{%s}" % module, "\\useglossary{lexlean.std.bool@1.2.0}", "\\useglossary{lexlean.std.nat@1.2.0}",
            "\\useglossary{prism.arch@1.0.0}", "\\importmodule{CInt}", "\\title{%s}" % title, "\\begin{semanticmodule}"]
    body, theorems = [], []
    for fn in fns:
        params = ", ".join(f"{p} : Nat" for p in fn.params)
        body.append("definition{\n  name: %s,\n  parameters: [%s],\n  result: Nat,\n  body: %s\n}\n" % (fn.lex, params, fn.body))
        for i, (args, r) in enumerate(fn.vectors, 1):
            call = f"({fn.lex} {' '.join(str(a) for a in args)})" if args else f"({fn.lex})"
            name = f"v_{fn.lex}_{i}"
            theorems.append(f"{module}.{name}")
            body.append("theorem{\n  name: %s,\n  parameters: [],\n  statement: ((%s =? %d) = true),\n  proof: decide{},\n  axioms: []\n}\n" % (name, call, r))
    return "\n".join(head + body + ["\\end{semanticmodule}", "\\end{lexlean}", ""]), theorems
