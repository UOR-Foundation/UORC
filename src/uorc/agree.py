"""Does an emitted model answer as the compiled original does, on memory as well as on the result?

For each function and each sampled call the original, compiled by clang at -O2, is run on arenas of
known bytes: one arena per pointer parameter. Its result and every arena byte afterwards are read
back. The model is then run on the same bytes at the same addresses by the small evaluator the
other lane keeps beside its prelude (evaluate.py; it is not LexLean and proves nothing).

A call is `agree` when result and memory are equal, `differ` when either is not, and `no claim`
when the model answers none, as it must for a read outside the arenas or a division by zero that
the original, being compiled, went through with.

Neither the prelude nor the evaluator is copied here: UORC_MODELLED names the folder that holds them.
"""
from __future__ import annotations

import importlib.util
import os
import pathlib
import random

from . import lift, modelled

ARENA, SLOTS = 64, 6   # the bytes behind a pointer argument whose type says no more, and the most such arguments
OBJECT, WINDOW = 1536, 4096   # the most of one object, and of an argument's memory with all that its pointers lead to
FUEL = 50_000   # rounds of a loop this slow evaluator goes, about 3 s; past them, no claim (the other lane's compiled driver goes 1,000,000)

# A kernel unit's flags that make code only a kernel can run or link: the harness is a user-space program,
# so these go and every -D, -I and -include stays, and the preprocessed text is the kernel's own.
KERNEL_ONLY = ("-ffreestanding", "-mno-red-zone", "-pg", "-mfentry", "-mskip-rax-setup", "-nostdlib", "-mrecord-mcount", "-mnop-mcount")
KERNEL_ONLY_PREFIX = ("-mcmodel=", "-mindirect-branch", "-mfunction-return", "-mretpoline", "-mharden-sls", "-fpatchable-function-entry",
                      "-fsanitize", "-mstack-protector-guard", "-fstack-protector", "-mpreferred-stack-boundary", "-mstack-alignment")
# Linux asks for -ftrivial-auto-var-init=zero: zeros in every local its function never set, and between the members of one it
# did. The second is kept, as the model has it. The first is not: the model says such a local is not set, and so must the record
UNSET = b" __attribute__((uninitialized))"
# Linux keeps a write through a null pointer in its own code by this flag. A unit built without it, a program that helps
# the build among them, may have such a write dropped, as C leaves it undefined; a sample that leads there would then
# return where the model, which carries the write out, does not agree. With the flag that original crashes: no claim.
NULL_KEPT = "-fno-delete-null-pointer-checks"
LIBC = {"sigaction", "sigaltstack", "printf", "fflush", "fork", "waitpid", "_exit", "main", "setitimer", "msync", "prctl", "memcpy", "memset", "memmove", "memcmp"}   # the harness and the compiler call these
COMPILE_FAILED = 125
TIME, TIME_LIMIT = "time", 50000   # a call that had not returned after this many microseconds of its own processor time
NESTED = 64   # the call sites that may wait for their own arguments at once
PAINT = 1 << 18   # the bytes of stack marked before a call, so that a local the function never set is known by its mark
TEXT_LIMIT = 256   # the bytes of a returned text that are shown, its NUL included
RECORDS, TIME_EXIT = 500, 98   # the calls one call may record: an endless loop of them would print until the machine's memory is full
OBJECT_LIMIT = 65536   # the most bytes of one object behind a pointer that a recorder copies
MOVED_EXIT = 96   # a callee changed a global the model names: the call is made again with stand-ins
CRASH_EXIT = 128   # and the signal: the exit status of a call that crashed
STUB, STUB_EXIT = "stub", 97   # a call that reached a function the harness only stubs; the exit status that says so
ANSWERS = {"int": 1, "_Bool": 2, "ptr": 3, "void": 3}   # what a stand-in answers, by its result's kind; see uorc_stand
OPAQUE = 4096   # bytes of storage for an extern object whose type the unit never completes


def sized(unit, g):
    """Whether a global's type is complete in the unit, so C can give it storage."""
    try:
        return bool(unit.size(unit.type(g["type"])))
    except (modelled.Refuse, KeyError, TypeError):
        return False


def model_assert(model):
    """The harness's check that it runs under the data model the unit was read under: a kernel builds with
    -funsigned-char, so the sign of char is the unit's, not the default dialect's."""
    sizes = " && ".join(f"sizeof({c}) == {model[k] // 8}" for c, k in (("short", "short"), ("int", "int"), ("long", "long"),
                                                                      ("long long", "long_long"), ("void *", "pointer")))
    sign = "(char)-1 < 0" if model["char_signed"] else "(char)-1 > 0"
    return f'_Static_assert({sizes} && {sign} && (-1 >> 1) == -1, "uorc: not the data model the unit was read under");'


class Crash(int):
    """The signal that ended a call, and where: `null` (the first page), `wild` (an address no memory can have: random bytes
    taken for a pointer), `denied` (memory that is there and may not be used so), or `unmapped`, with the address."""
    fault = None


def fault_word(text):
    """What uorc_crashed printed of a crash, as KIND:ADDRESS, or None where it printed nothing."""
    import re
    found = re.findall(r"fault:(\d+):([0-9a-f]+) ", text)
    if not found:
        return None
    code, address = int(found[-1][0]), int(found[-1][1], 16)
    # 128 is SI_KERNEL: the processor names no address for one that is none. 2 is SEGV_ACCERR
    kind = "wild" if code == 128 else "null" if address < 4096 else "denied" if code == 2 else "unmapped"
    return f"{kind}:{address:x}"


def undefined(text):
    """The symbols a failed link names as undefined, in GNU ld's words or lld's."""
    import re
    return set(re.findall(r"undefined reference to [`']([^'`]+)'", text)) | set(re.findall(r"undefined symbol: (\S+)", text))


def repeated(text):
    """The symbols an assembler says the file had already defined when the harness defined them."""
    import re
    return set(re.findall(r"symbol '([^']+)' is already defined", text))


def own(name):
    """A function as the harness reaches it: the source's main is renamed so the harness has its own."""
    return "uorc_original_main" if name == "main" else name


def harness_flags(flags, source):
    """The unit's flags for a user-space harness read from stdin: kernel-only code generation dropped, the source's own
    folder searched for its quoted includes as when clang reads the file itself."""
    kept = [f for f in flags if f not in KERNEL_ONLY and not f.startswith(KERNEL_ONLY_PREFIX)]
    return kept + ([NULL_KEPT] if null_kept_added(flags) else []) + ["-iquote", str(pathlib.PurePosixPath(source).parent)]


def null_kept_added(flags):
    """Whether the harness compiles a unit with NULL_KEPT where the unit's own command does not: to be said of its results."""
    return [f for f in flags if f in (NULL_KEPT, "-fdelete-null-pointer-checks")][-1:] != [NULL_KEPT]


def after_preprocessing(flags):
    """The flags that compile text already preprocessed: no macro is defined and no file included a second time."""
    out, skip = [], False
    for f in flags:
        if skip:
            skip = False
        elif f in ("-include", "-imacros", "-D", "-U"):
            skip = True
        elif not f.startswith(("-D", "-U", "-include", "-imacros", "-Wp,")):
            out.append(f)
    return out


def preprocessed(compiler, flags, source, cwd, wanted):
    """The unit's text after preprocessing, in it the node of each wanted function, the names of its functions that
    hold assembly, and those of the functions declared only to be an error when called. No macro is left in that text, so a call a macro wrote has a place of its own, where the recorder can
    be put. A function declared to be an error where a call of it is left, as BUILD_BUG_ON's is, loses that attribute: a
    recorder calls an inline function by itself, without the constant arguments its callers give, and so cannot show
    that such a call is never made. One that is made jumps into memory that does not run."""
    import re
    import tempfile
    from . import signatures
    with tempfile.TemporaryDirectory() as folder:
        path = str(pathlib.Path(folder) / "unit.c").replace("\\", "/")
        signatures.run(compiler, list(flags) + ["-w", "-E", str(source).replace("\\", "/"), "-o", path], cwd)
        checks = set()

        def blank(m):
            named = re.search(rb"(\w+)\s*\([^()]*\)\s*$", m.string[max(0, m.start() - 200):m.start()])
            if named:
                checks.add(named.group(1).decode())
            return b" " * len(m.group())
        text = re.sub(rb'__attribute__\(\((?:__error__|error)\((?:\s*"(?:[^"\\\n]|\\.)*")+\s*\)\)\)', blank,
                      pathlib.Path(path).read_bytes())
        pathlib.Path(path).write_bytes(text)
        nodes, assembly = {}, set()
        for n, raw in signatures.top_level(compiler, after_preprocessing(flags) + ["-w", "-fsyntax-only", "-Xclang", "-ast-dump=json", path], cwd):
            if n.get("kind") != "FunctionDecl" or not any(c.get("kind") == "CompoundStmt" for c in n.get("inner", [])):
                continue
            if n["name"] in wanted:
                nodes[n["name"]] = n
            if '"GCCAsmStmt"' in raw:
                assembly.add(n["name"])
        return text, nodes, assembly, checks


def tools():
    """(Machine factory, prelude path) from the other lane's folder, or None when it is not on this machine."""
    folder = os.environ.get("UORC_MODELLED")
    if not folder or not (pathlib.Path(folder) / "evaluate.py").exists() or not (pathlib.Path(folder) / "prelude.lex").exists():
        return None
    spec = importlib.util.spec_from_file_location("uorc_modelled_evaluate", pathlib.Path(folder) / "evaluate.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module, pathlib.Path(folder) / "prelude.lex"


def prelude_text(prelude):
    """The prelude, and kImport beside it when that file is there: what a model with calls needs."""
    imports = prelude.parent / "imports.lex"
    return prelude.read_text(encoding="utf-8") + ("\n" + imports.read_text(encoding="utf-8") if imports.exists() else "")


class Imp:
    """One call the original made across a boundary, as the recorder printed it: imp:SYMBOL:real:a0,..,a5:writes:ret."""

    def __init__(self, word):
        _, self.sym, self.kind, args, writes, ret = word.split(":")
        # an argument is its value, or *HEX: a pointer into memory no window holds, matched by the bytes behind it
        self.word, self.ret = word, int(ret, 16)
        # in a *HEX argument __ is a byte the caller never set, kept as None
        self.args = [[None if a[i:i + 2] == "__" else int(a[i:i + 2], 16) for i in range(1, len(a), 2)] if a.startswith("*") else int(a, 16)
                     for a in args.split(",")]
        parts = writes.split(",") if writes else []
        self.outside = "outside" in parts   # a write the recorder had no window for, alone or after others
        self.writes = []   # (("w", window) or ("a", argument), offset, bytes)
        for part in ([] if self.outside else parts):
            place, data = part.split("=")
            w, offset = place.split("+")
            where = ("a", int(w[1:])) if w.startswith("a") else ("w", int(w))
            self.writes.append((where, int(offset, 16), bytes.fromhex(data)))


def imports_for(records, registers, boundaries):
    """The imports map one call of the model is given: each callee answers what the original's callee did with the same
    arguments, its writes laid on the memory, or trapped when the original made no such call."""
    out = {}
    for sym, count, _ in boundaries:
        def answer(memory, args, sym=sym, count=count):
            def match(r):
                """same, other, or unknown: a span byte that one side set and the other did not, with every byte both set
                agreeing. A byte neither set is the same question."""
                unknown = False
                for k in range(count):
                    want, got = r.args[k], args[k]
                    if not isinstance(want, list):
                        if want != got:
                            return "other"
                        continue
                    for i, b in enumerate(want):   # matched by the bytes at the model's own argument, never by its value
                        have = memory.get(got + i)
                        if have is None or b is None:
                            unknown |= have is not b
                        elif have != b:
                            if not any(made_address(memory, got + i - j) for j in range(8)):
                                return "other"
                            unknown = True   # of an address the model made up: the original's is elsewhere, as the other lane's answerOf says
                return "unknown" if unknown else "same"
            verdicts = [(r, match(r)) for r in records if r.sym == sym]
            same = [r for r, v in verdicts if v == "same"]
            if any((r.ret, r.writes) != (same[0].ret, same[0].writes) for r in same):
                return ("Option.none",)   # asked the same more than once and answered differently, by memory the recording
                # does not show: which answer this call had is not known, so no claim
            for r, v in verdicts:
                if v == "same":
                    after = dict(memory)
                    for (kind, w), offset, data in r.writes:
                        start = (registers[w] if kind == "w" else args[w]) + offset
                        for i, b in enumerate(data):
                            after[start + i] = b
                    return ("Option.some", ("Ran.returned", after, r.ret))
            if any(v == "unknown" for _, v in verdicts):
                return ("Option.none",)   # as the other lane's answerOf (PR 247): not known, so no claim
            return ("Option.some", ("Ran.trapped",))
        out[modelled.import_id(sym)] = lambda m, answer=answer: lambda a: lambda b: lambda c: lambda d: lambda e: lambda f: answer(m, [a, b, c, d, e, f])
    return out


def start(node):
    """The byte offset in the file where a function begins, or None when clang places its start inside a macro
    another file defines (a definition written by a macro still has its use in this file: that offset is taken)."""
    begin = node.get("range", {}).get("begin", {})
    if "offset" in begin and "spellingLoc" not in begin:
        return begin["offset"]
    use = begin.get("expansionLoc", {})
    return use["offset"] if "offset" in use and "includedFrom" not in use else None


def returns(unit, decl):
    """A callee's result type. clang writes a callee that never returns `void (int) __attribute__((noreturn))`: the
    attribute is no part of the result."""
    import re
    return unit.types.result(re.sub(r"(\s*__attribute__\(\([^()]*\)\))+$", "", decl["type"]["qualType"]))


def spelled(p):
    """A parameter's type as a declaration of the harness may write it. clang names a va_list by the struct behind it,
    and a prototype that names that struct declares a new one, different in each prototype."""
    return p["type"]["qualType"].replace("struct __va_list_tag *", "__typeof__(&(*(__builtin_va_list *)0)[0])")


def recorder_signature(unit, decl, name, parms):
    """A recorder's declarator, every type written through __typeof__ so a function pointer, an array or a va_list
    reads as one type name, the same in the declaration placed before the caller and in the definition."""
    formals = ", ".join(f"__typeof__({spelled(p)}) a{i}" for i, p in enumerate(parms)) or "void"
    return f"__typeof__({returns(unit, decl)['c_type']}) uorc_rec_{name}({formals})"


def scalar_call(unit, decl):
    """Whether every parameter and the result of a callee are values the recorder prints as one number: integers,
    pointers, or a void result. A struct, a union or a float is not, and its calls cannot be recorded yet."""
    try:
        types = [unit.type(returns(unit, decl)["c_type"])]
        types += [unit.type(p["type"]) for p in decl.get("inner", []) if p.get("kind") == "ParmVarDecl"]
    except (modelled.Refuse, KeyError):
        return False   # a type the lift does not read, a float among them
    return all(t.kind in ("int", "ptr") or (t.kind == "void" and k == 0) for k, t in enumerate(types))


def stands(unit, name):
    """How the stand-in for a function no unit here defines may answer: any integer, 0 or 1, no object, or nothing to
    answer. None where it must stop the call: a callee that never returns, or whose result is no single value."""
    decl = unit.decls.get(name)
    if decl is None or "noreturn" in decl["type"]["qualType"]:
        return None
    try:
        t = unit.type(returns(unit, decl)["c_type"])
    except modelled.Refuse:
        return None
    return ANSWERS["_Bool" if t.kind == "int" and t.name == "_Bool" else t.kind] if t.kind in ANSWERS else None


def constant_text(a):
    """The bytes of constant text an argument points at the start of, its NUL included: a string literal's, those
    of a constant array of characters, or the function's own name (__func__). None for any other argument."""
    import re
    while a.get("kind") in ("ImplicitCastExpr", "ParenExpr", "CStyleCastExpr") and a.get("inner"):
        a = a["inner"][-1]
    if a.get("kind") not in ("StringLiteral", "DeclRefExpr", "PredefinedExpr"):
        return None
    if a["kind"] == "DeclRefExpr" and a.get("referencedDecl", {}).get("kind") != "VarDecl":
        return None
    m = re.fullmatch(r"(const )?char\s*\[(\d+)\]", a.get("type", {}).get("qualType", ""))
    return int(m.group(2)) if m and (m.group(1) or a["kind"] != "DeclRefExpr") else None


def passed(unit, n, decl):
    """The parameters a recorder of this call takes: the callee's own, then one for each argument a variadic callee is
    given beyond them. None when one of those is no integer and no pointer."""
    own_ = [c for c in decl.get("inner", []) if c.get("kind") == "ParmVarDecl"]
    if not decl.get("variadic"):
        return own_
    more = []
    for a in n["inner"][1 + len(own_):]:
        try:
            t = unit.type(a["type"])
        except modelled.Refuse:
            return None
        if t.kind not in ("int", "ptr"):
            return None
        # constant characters keep their type: what is at them is text, which a recorder shows by its bytes
        text = t.kind == "ptr" and a["type"]["qualType"] == "const char *"
        more.append({"kind": "ParmVarDecl", "type": {"qualType": lift.UNSIGNED[t.bits] if t.kind == "int" else "const char *" if text else "const void *"}})
    return own_ + more


def constant_target(to):
    """Whether what a pointer points at is declared constant: a callee given one is not expected to write there."""
    return not to or (to.rstrip().endswith("const") if "*" in to else "const" in to.split())


def left_there(unit, to):
    """What a stand-in leaves where its caller gave it a place never set: 1, the address of the sample memory, where a
    pointer is wanted; 63, a small number, for an integer; 2, zeros and ones, for anything else, a _Bool may be in it."""
    try:
        t = unit.type(to)
    except modelled.Refuse:
        return 2
    return 1 if t.kind == "ptr" else 63 if t.kind == "int" and t.name != "_Bool" else 2


def recorders(unit, functions, emitted, source, never=(), checks=()):
    """The source with each call an emitted function makes renamed to a recorder, and the recorders' C.
    never: callees a recorder must not name, since they do not compile by themselves; a stand-in answers for each.
    checks: functions that are an error when called: a compiler that builds the file has shown no call of one is made, so
    none is recorded, and an original that did reach one would crash and make no claim.
    Returns (source, recorders text, names of functions whose calls could not be recorded, with why)."""
    edits, wanted, cannot, variants = [], {}, {}, {}
    for node in functions:
        if node["name"] not in emitted:
            continue
        for n in modelled.walk(node):
            if n["kind"] == "VarDecl" and "init" not in n and "storageClass" not in n and "tls" not in n:
                end = n["range"]["end"]   # after the declarator, where each of `int a, b[4];` takes its own
                if "offset" in end and "spellingLoc" not in end:
                    edits.append((end["offset"] + end["tokLen"], 0, UNSET))
            if n["kind"] != "CallExpr":
                continue
            f = n["inner"][0]
            while f.get("kind") in ("ImplicitCastExpr", "ParenExpr"):
                f = f["inner"][0]
            if f.get("kind") != "DeclRefExpr" or f["referencedDecl"]["kind"] != "FunctionDecl":
                continue
            name, begin = f["referencedDecl"]["name"], f["range"]["begin"]
            if name in checks:
                continue
            if name in modelled.INLINE:
                continue   # the model computes it in place: not a boundary, nothing to record
            decl = unit.decls.get(name)
            given = passed(unit, n, decl) if decl else None
            why = ("a call whose place in the text clang does not say" if "spellingLoc" in begin or "offset" not in begin else
                   "a callee the file does not declare" if decl is None else
                   "a callee with no prototype" if "(" not in decl["type"]["qualType"]
                   or (decl["type"]["qualType"].endswith("()") and not any(c.get("kind") == "ParmVarDecl" for c in decl.get("inner", []))) else
                   "a callee that takes or returns a value the recorder cannot print (a struct, a union or a float)" if given is None or not scalar_call(unit, decl) else
                   "a function whose start clang does not say" if start(node) is None else None)
            if why:
                cannot[node["name"]] = why
                continue
            local = {n2["id"]: n2 for n2 in modelled.walk(node) if n2["kind"] in ("VarDecl", "ParmVarDecl")
                     and n2.get("storageClass") not in ("static", "extern", "register")}   # a register local has no address to span from
            spans = []
            for k, a in enumerate(n["inner"][1:]):   # the local object each pointer argument is taken from: the span runs to its end
                refs = {r["referencedDecl"]["id"]: r["referencedDecl"]["name"] for r in modelled.walk(a)
                        if r["kind"] == "DeclRefExpr" and r["referencedDecl"]["id"] in local}
                if len(refs) == 1 and "*" in a["type"]["qualType"]:
                    obj = next(iter(refs.values()))
                    spans.append(f"uorc_span({k}, (const unsigned char *)&({obj}), sizeof({obj}))")
                elif constant_text(a):
                    spans.append(f"uorc_text({k}, {constant_text(a)})")
            key = name   # one recorder a callee; a variadic one has a recorder for each list of types it is given
            if decl.get("variadic"):
                shapes = variants.setdefault(name, [])
                types = [p["type"]["qualType"] for p in given]
                if types not in shapes:
                    shapes.append(types)
                key = f"{name}_{shapes.index(types)}_variadic"
            edits.append((begin["offset"], begin["tokLen"], f"({', '.join(['uorc_site()', *spans, f'uorc_rec_{key}'])})".encode()))
            wanted[key] = (name, decl, given)
            edits.append((start(node), 0, f"static {recorder_signature(unit, decl, key, given)};\n".encode()))
    for at, length, text in sorted(set(edits), key=lambda e: (-e[0], -e[1])):
        source = source[:at] + text + source[at + length:]
    parts = []
    for key, (name, decl, parms) in sorted(wanted.items()):
        result = returns(unit, decl)
        rt = unit.type(result["c_type"])
        formals = ", ".join(f"__typeof__({spelled(p)}) a{i}" for i, p in enumerate(parms)) or "void"
        actuals = ", ".join(f"a{i}" for i in range(len(parms)))
        answers = stands(unit, name)
        if name in never and not answers:
            raise modelled.Refuse("harness", f"does not compile: {name}, which no stand-in answers for")
        given, call = f'uorc_stand("{name}", {answers})', f"callee({actuals})"
        if rt.kind == "void":
            make = f"{given};" if name in never else f"if (uorc_alone) {given}; else {call};" if answers else f"{call};"
        else:
            own_type = f"__typeof__({result['c_type']})"
            make = f"{own_type} r = " + (f"({own_type}){given};" if name in never else f"uorc_alone ? ({own_type}){given} : {call};" if answers else f"{call};")
        back = "0ULL" if rt.kind == "void" else f"(unsigned long long)({lift.UNSIGNED[rt.bits]})r"
        before, shown, after, left = [], [], [], []
        for i, p in enumerate(parms):
            t = unit.type(p["type"])
            sep = "" if i == 0 else ","
            if t.kind != "ptr":
                shown.append(f'uorc_printf("{sep}%llx", (unsigned long long)({lift.UNSIGNED[t.bits]})a{i});')
                continue
            try:   # the bytes a callee is taken to read and write behind a pointer: one object of the type it points at
                size = unit.size(unit.type(t.to)) if t.to else None
            except modelled.Refuse:
                size = None
            text = bool(t.to) and constant_target(t.to) and t.to.split()[-1] == "char"
            if size and t.to.split()[-1] in ("void", "char"):
                size = None   # a byte pointer may reach any length: one object of its type claims nothing
            if size and size > OBJECT_LIMIT:
                size = None   # no room to keep a copy of it
            # the span: to the end of the local object the caller took the pointer from, when the call site said which;
            # else one object of the pointed-at type; else none, and the record is outside
            before.append(f"const unsigned char *p{i} = (const unsigned char *)a{i}; int f{i} = a{i} && !uorc_in_arena(p{i}) && !uorc_in_global(p{i}) && !uorc_handed(p{i}) && !uorc_nowhere(p{i});"
                          f" int n{i} = uorc_span_of({i}, p{i}, {size or 0}); unsigned char b{i}[{max(modelled.STACK_LIMIT, size or 0)}], u{i}[{max(modelled.STACK_LIMIT, size or 0)}];"
                          + (f" if (f{i} && !n{i}) n{i} = uorc_text_at(p{i});" if text else "") +   # the caller chose among constant texts
                          f" if (f{i}) for (int k = 0; k < n{i}; k++) b{i}[k] = ((const volatile unsigned char *)p{i})[k];"
                          f" if (f{i}) uorc_unset(p{i}, n{i}, u{i});")   # volatile: an object never written is still read as it lies
            shown.append(f'if (f{i}) {{ if (!n{i}) {{ uorc_lost = 1; uorc_printf("{sep}*"); }} else {{ uorc_printf("{sep}*"); for (int k = 0; k < n{i}; k++) if (u{i}[k]) uorc_printf("__"); else uorc_printf("%02x", b{i}[k]); }} }}'
                         f' else uorc_printf("{sep}%llx", (unsigned long long)(unsigned long)a{i});')
            if answers and not constant_target(t.to):
                left.append(f"if (f{i}) uorc_leave(p{i}, n{i}, u{i}, b{i}, {left_there(unit, t.to)});")
            after.append(f"if (f{i} && n{i}) uorc_ptr_writes({i}, b{i}, p{i}, n{i});")
        shown += [f'uorc_printf("{"" if len(parms) + k == 0 else ","}0");' for k in range(6 - len(parms))]   # a callee with no parameters starts with no comma
        parts.append(f"""static {recorder_signature(unit, decl, key, parms)}
{{
	{"" if name in never else f"__typeof__({name}) *volatile callee = {name};"}   /* volatile: a callee declared const or pure is still called here, before its record */
	if (uorc_depth) {{   /* a call made inside a recorded callee: the model asks the callee alone, whose record holds all this one does */
		uorc_at--;
		{make}
		return{'' if rt.kind == 'void' else ' r'};
	}}
	unsigned char was[uorc_used], held[uorc_watched + 1];
	uorc_hold(held);
	for (int i = 0; i < uorc_used; i++) was[i] = uorc_arena[i];
	{' '.join(before)}
	uorc_at--;
	int stood = uorc_stood, used = uorc_used, end = uorc_slot_end[0];
	uorc_stood = 0;
	uorc_by = 0;
	uorc_depth = 1;
	{make}
	uorc_depth = 0;
	uorc_lost = 0;
	/* a callee that wrote far past the arena (memcpy of 2^64 - 2 bytes returns) wrote over the harness too, and nothing it
	   would record from here can be trusted: again, with stand-ins, which write nothing */
	if (uorc_used != used || uorc_slot_end[0] != end || (uorc_stood & ~1)) uorc_exit({MOVED_EXIT});
	if (uorc_moved(held)) {{   /* the record keeps no write to a global: again, with stand-ins, which write none */
		if (!uorc_alone) uorc_exit({MOVED_EXIT});
		uorc_lost = 1;
	}}
	{f'if (uorc_by && uorc_named(uorc_by, "{name}")) {{ ' + ' '.join(left) + ' }' if left else ""}
	if (++uorc_recorded > {RECORDS}) uorc_exit({TIME_EXIT});
	uorc_printf("imp:{name}:%s:", uorc_stood ? "stub" : "real");   /* stub: a stand-in answered, here or further down */
	uorc_stood |= stood;
	{' '.join(shown)}
	uorc_printf(":");
	if (uorc_lost) uorc_printf("outside");
	else {{ uorc_sep = 0; uorc_writes(was); {' '.join(after)} }}
	uorc_printf(":%llx ", {back});
	return{'' if rt.kind == 'void' else ' r'};
}}
""")
    return source, "".join(parts), cannot



def leaves(unit, t, at, limit):
    """Where a value of type t at offset at holds a _Bool or a pointer to an object: (offset, None or the type pointed at)."""
    if t.kind == "int" and t.name == "_Bool":
        yield at, None
    elif t.kind == "ptr" and t.to:
        yield at, t.to
    elif t.kind == "arr" and t.count:
        of = unit.type(t.to)
        step = unit.size(of)
        for i in range(min(t.count, limit // step + 1) if step else 0):
            yield from leaves(unit, of, at + i * step, limit)
    elif t.kind == "rec" and t.name in unit.layouts:
        for f in unit.layouts[t.name]["fields"]:   # a member that is a struct is listed with its own members
            if f["kind"] in ("bool", "pointer", "array") and not f["bit_field"]:
                try:
                    yield from leaves(unit, unit.type({"qualType": f["c_type"]}), at + f["offset_bits"] // 8, limit)
                except modelled.Refuse:
                    pass


def repeated_leaves(unit, c_type, limit):
    """The leaves below limit of memory holding values of a type one after another. A type with no layout, or one the
    lift does not read, gives none: no model names a _Bool or a pointer in it."""
    try:
        t = unit.type(c_type)
        size = unit.size(t)
        once = sorted(set(leaves(unit, t, 0, limit)), key=lambda e: e[0]) if size else []
    except modelled.Refuse:
        return []
    if not once:
        return []   # none, or an empty struct, which has no size to step by
    return [(at + o, to) for at in range(0, limit, size) for o, to in once if at + o + (8 if to else 1) <= limit]


def bools(unit, c_type, limit):
    """The offsets below limit that hold a _Bool, in memory holding values of a type one after another. The harness fills
    memory with any bytes, and C gives a _Bool byte other than 0 or 1 no meaning: those bytes are kept to their low bit."""
    return [o for o, to in repeated_leaves(unit, c_type, limit) if to is None]


def pointee(unit, to):
    """One name for a type pointed at, however it is qualified or written."""
    return unit.types.canonical(" ".join(w for w in to.split() if w not in ("const", "volatile", "restrict")))


def pointed_at(unit, node):
    """The types a function's body points at: only memory of these is worth giving a shape."""
    out = set()
    for n in modelled.walk(node):
        try:
            t = unit.type(n["type"]) if "type" in n else None
        except (modelled.Refuse, KeyError):
            continue
        if t is not None and t.kind == "ptr" and t.to:
            out.add(pointee(unit, t.to))
    return out


NUL, NULL = -1, -2   # in a shape: a zero byte, and a pointer that is always null


AHEAD = 64   # the bytes of memory in front of a pointer argument the function moves back from
# A parameter that is a function: the sample hands in a stand-in, at an address chosen here and laid by the harness, one for
# each number of parameters it may take (see uorc_through). Above every address the model makes up.
THROUGH, THROUGH_STEP, THROUGH_MOST = 0x6F0000000000, 64, 3


def through_window(at):
    """The memory at a stand-in's address, as the record shows it: a jump over its own address, then that address. The
    other lane's driver gives its stand-in to every eight bytes of a window, so the address must be found in one."""
    return bytes.fromhex("eb0e909090909090") + at.to_bytes(8, "little")


def handed(unit, p):
    """How many parameters the function behind a parameter takes, when a stand-in can be handed in for it: each a
    pointer or a 64-bit integer, three at most, since the stand-in is asked by three whole registers. None otherwise: a
    narrower one leaves the rest of its register as it lay, which the model does not have."""
    try:
        s = unit.types.canonical(p["type"].get("desugaredQualType") or p["type"]["qualType"])
        head, star, tail = s.partition("(*)(")
        if not star or not tail.endswith(")") or "(" in head:
            return None
        if unit.type(head.strip()).kind not in ("int", "ptr", "void"):
            return None
        inside, parts, depth = tail[:-1], [""], 0
        for c in inside:
            depth += {"(": 1, ")": -1}.get(c, 0)
            if c == "," and depth == 0:
                parts.append("")
            else:
                parts[-1] += c
        parts = [] if inside.strip() in ("void", "") else [x.strip() for x in parts]
        if len(parts) > THROUGH_MOST or any("..." in x or "(" in x for x in parts):
            return None
        for x in parts:
            t = unit.type(x)
            if not (t.kind == "ptr" or t.kind == "int" and t.bits == 64 and getattr(t, "name", None) != "_Bool"):
                return None
        return len(parts)
    except Exception:   # a type this reader cannot name: no stand-in, as before
        return None


class Through:
    """The first call the original made of the stand-in it was handed, as it printed it: call:a,b,c>ret. Carried with the
    recorded callees to the calls file; no import is answered from it."""
    sym, kind, outside, writes = "", "real", False, ()

    def __init__(self, word):
        args, _, ret = word[5:].partition(">")
        self.word, self.args, self.ret = word, [int(a, 16) for a in args.split(",")], int(ret, 16)


def moves_back(node, parm):
    """Whether a function steps back from a pointer argument: `p--`, `--p`, `p -= n`, or `p - n` of a number. argv_free is given
    the second of the pointers it frees, and reads the first."""
    def is_parm(e):
        while e.get("kind") in ("ImplicitCastExpr", "ParenExpr") and e.get("inner"):
            e = e["inner"][0]
        return e.get("kind") == "DeclRefExpr" and e.get("referencedDecl", {}).get("id") == parm["id"]
    for n in modelled.walk(node):
        if n.get("opcode") in ("--", "-=", "-") and n.get("inner") and is_parm(n["inner"][0]):
            if n["opcode"] == "--" or len(n["inner"]) == 2 and "*" not in n["inner"][1].get("type", {}).get("qualType", "*"):
                return True
    return False


def shape(unit, to, wanted):
    """The memory behind one pointer argument: (bytes, offsets of a _Bool, [(offset, target, may be null)]).
    First the object itself, then one object per type its pointers lead to, where the function points at that type; a
    pointer to its own type leads to a second object, whose own is null, so a chain ends. A struct of two pointers to its
    own type is a ring, as a list's head is: both lead to itself, a list of no members. Bytes a string may be read from
    hold a zero. A pointer with no room left, or of another type, keeps its random bytes and leads nowhere."""
    def extent(c_type):
        try:
            return unit.size(unit.type(c_type))
        except modelled.Refuse:
            return None
    flat, points, placed, queue = [], [], {}, []
    size = -(-min(max(extent(to) or 0, ARENA), OBJECT) // 64) * 64
    end = size

    def place(c_type, name):
        """A new object of a type, and where; None when the argument's memory is full."""
        nonlocal end
        wide = extent(c_type)
        text = not wide or name in ("char", "void") or wide < 8
        take = -(-min(ARENA if text else wide, OBJECT) // 16) * 16
        if end + take > WINDOW:
            return None
        at, end = end, end + take
        if name == "char":
            points.append((at + 31, NUL, False))
        placed.setdefault(name, []).append(at)
        queue.append((at, c_type, name, take))
        return at

    first = pointee(unit, to)
    placed[first] = [0]
    queue.append((0, to, first, size))
    while queue:
        start, c_type, name, limit = queue.pop(0)
        found = repeated_leaves(unit, c_type, limit)
        flat += [start + o for o, t in found if t is None]
        held = dict((o, pointee(unit, t)) for o, t in reversed(found) if t is not None)
        written = {o: t for o, t in reversed(found) if t is not None}
        done = -8
        for o in sorted(held):
            if o < done + 8:
                continue   # a union's other member, or the second pointer of a ring
            target = held[o]
            if target not in wanted or "(" in written[o]:
                continue
            own = [k for k, t in leaves_of(unit, target) if t == target]
            if own == [0, 8] and extent(target) == 16 and held.get(o + 8) == target:
                points.extend([(start + o, start + o, False), (start + o + 8, start + o, False)])
                done = o + 8
                continue
            done = o
            here = placed.get(target, [])
            turn = here.index(start) + 1 if target == name and start in here else 0
            if turn > 1:
                points.append((start + o, NULL, False))
                continue
            at = here[turn] if turn < len(here) else place(written[o], target)
            if at is not None:
                points.append((start + o, at, True))
    return -(-end // 64) * 64, flat, points


def leaves_of(unit, name):
    """The pointers one object of a type holds, each with the one name of the type it points at."""
    try:
        return sorted({(o, pointee(unit, t)) for o, t in leaves(unit, unit.type(name), 0, OBJECT) if t is not None})
    except modelled.Refuse:
        return []


def pointed(memory, base, points, seed):
    """Lay a shape's pointers on the filled bytes: the same rule as uorc_point in C. Each that may be null is, in one
    call of eight."""
    for k, (at, target, may) in enumerate(points):
        if target == NUL:
            memory[at] = 0
        else:
            value = 0 if target == NULL or (may and (seed * 7 + k * 3) % 8 == 0) else base + target
            memory[at:at + 8] = value.to_bytes(8, "little")


def fill(seed, size=ARENA * SLOTS):
    """The bytes the arena holds before call number seed: the same rule in C and here. In one call of four most are zero:
    memory of any bytes hardly ever holds a small count, a false flag or an empty list."""
    x, out = (seed * 2654435761 + 12345) & 0xFFFFFFFF, []
    for _ in range(size):
        x = (x * 1103515245 + 12345) & 0xFFFFFFFF
        out.append(0 if seed % 4 == 3 and x >> 29 else (x >> 16) & 0xFF)
    for i in range(0, size - 7, 8):   # as uorc_far: no address of the harness itself
        if out[i + 2] >= 0x40 and not any(out[i + 3:i + 8]):
            out[i + 3] = 0x7F
    return out


def samples(name, widths, pointers, n, booleans=None):
    """Arguments for the integer parameters: small values first, so an index stays inside its arena, then each width's ends.
    A _Bool parameter (booleans[i]) is given 0 or 1 only: the original holds any other value passed to it as 1, so a
    sample of 2 would be a call no caller can make."""
    rnd, out = random.Random(name), []
    booleans = booleans or [False] * len(widths)
    for r in range(n):
        args = []
        for i, bits in enumerate(widths):
            m = 1 << bits
            pool = [0, 1, 2, 3, 5, 7, m - 1, m // 2, m // 2 - 1, 31, 32, 33, 63, 64, m - 2, rnd.randrange(m)]
            args.append(None if pointers[i] else pool[(r + 5 * i) % len(pool)] if r < 16 else rnd.randrange(m))
            if booleans[i] and args[-1] is not None:
                args[-1] = int(args[-1] != 0)
        out.append(args)
    return out


def used_bytes(windows):
    """The bytes of the arena a call has: its arguments' windows, one after another, and never none."""
    return sum(windows[-1]) if windows else ARENA


UNFINISHED = []   # why the last compiled original that did not finish its calls stopped, for the error that says so


def text_result(node):
    """Whether a function returns a pointer to characters: what it returns may be constant text."""
    import re
    return bool(re.match(r"(const )?char \*(const )?\s*\(", node["type"]["qualType"]))


def originals(source: bytes, plans, absent=(), recorded="", named=None, weak=(), flags=None, cwd=None, model=None, complete=None, flat=None, stand=None):
    """Run every planned call of the compiled original. plans: (function node, result bits, [(c type, value or None)]).
    named: per plan, the globals its model names [(parameter, symbol, internal, size, writable)]: each writable one is
    filled with seeded bytes first, and each is shown after the call as g:ADDRESS:BEFORE:AFTER. weak: globals the file
    declares and does not define, given storage here so it links. flat: per plan, each pointer argument's (start, bytes) in
    the arena, the arena offsets that hold a _Bool and per global its own, each kept to its low bit once filled, the
    pointers then laid on it (see shape), and per global the places of its pointers (see uorc_empty). stand: how the stand-in for each absent function answers
    (see stands); one not named there ends the call. A call that ends the process is made
    again with a stand-in for every recorded callee: one that cannot run here tells nothing of its caller."""
    lines = []
    complete = complete or {}
    named = named or [[] for _ in plans]
    tables = {}   # the calls of one function share one table of pointers
    flat = flat or [([(ARENA * k, ARENA) for k in range(sum(v is None for _, v in args))], [], [[] for _ in gl], [], [[] for _ in gl]) for (_, _, args), gl in zip(plans, named)]
    for seed, ((node, bits, args), globals_, (windows, low, lows, points, links)) in enumerate(zip(plans, named, flat)):
        slot, actual, mapping = 0, [], []
        for at, (c_type, value) in enumerate(args):
            if value is None:
                actual.append(f"({c_type})(uorc_arena + {windows[slot][0]})")
                mapping.append(f"uorc_slot_reg[{slot}] = {at}; uorc_slot_at[{slot}] = {windows[slot][0]}; uorc_slot_end[{slot}] = {sum(windows[slot])};")
                slot += 1
            else:
                actual.append(f"({c_type}){value}ULL")
        call = f"uorc_f_{node['name']}({', '.join(actual)})"   # through a volatile pointer: the compiled body runs, nothing is folded
        result = f"uorc_r = (unsigned long long)({lift.UNSIGNED[bits]})({call});" if bits else f"{call}; uorc_r = 0;"
        before = " ".join(f"uorc_gfill((unsigned char *)&{sym}, {size}, {seed * 31 + k}, {int(writable)});"
                          + (f" uorc_low((unsigned char *)&{sym}, (const int[]){{{', '.join(map(str, lows[k]))}}}, {len(lows[k])});" if writable and lows[k] else "")
                          + (f" uorc_empty((unsigned char *)&{sym}, (const int[]){{{', '.join(map(str, links[k]))}}}, {len(links[k])});" if writable and links[k] and seed % 4 == 3 else "") +
                          f" uorc_watch((const unsigned char *)&{sym}, {size});"
                          f" unsigned char uorc_g{k}[{size}]; for (int i = 0; i < {size}; i++) uorc_g{k}[i] = ((volatile unsigned char *)&{sym})[i];"
                          for k, (_, sym, _, size, writable) in enumerate(globals_))
        after = " ".join(f"uorc_gshow((const unsigned char *)&{sym}, uorc_g{k}, {size});" for k, (_, sym, _, size, _) in enumerate(globals_))
        kept = f"uorc_low(uorc_arena, (const int[]){{{', '.join(map(str, low))}}}, {len(low)}); " if low else ""
        if points:
            table = tables.setdefault(tuple(points), f"uorc_points_{len(tables)}")
            kept += f"uorc_point({table}, {len(points)}, {seed}); "
        lines.append(f"\tif (uorc_child()) {{ uorc_fill({seed}, {used_bytes(windows)}); {kept}{before} {' '.join(mapping)} uorc_paint(); uorc_keep(__builtin_alloca(256)); {result} {after} uorc_show({int(text_result(node))}); }}")
    # a function the unit names and no unit here defines: reaching it says so and ends the call, which then tests nothing
    stub = {n: f'static const char uorc_sn_{k}[] __attribute__((used)) = "{n}";\n'
               f'__asm__(".weak {n}\\n{n}: lea uorc_sn_{k}(%rip), %rdi\\n mov ${(stand or {}).get(n) or 0}, %esi\\n jmp uorc_stand");\n'
            for k, n in enumerate(sorted(set(absent) - LIBC))}
    stubs = "".join(stub.values())
    opaque = "".join(f"static __typeof__({own(n)}) *volatile uorc_f_{n} = {own(n)};\n" for n in sorted({node["name"] for node, _, _ in plans}))
    driver = f"""
#undef main
#pragma GCC visibility push(default)   /* a file may hide every symbol declared after it, libc's among them */
{stubs}{opaque}int uorc_printf(const char *, ...) __asm__("printf");   /* libc by its own symbol: a unit may declare these otherwise */
int uorc_fflush(void *) __asm__("fflush");
int uorc_fork(void) __asm__("fork");
int uorc_waitpid(int, int *, int) __asm__("waitpid");
void uorc_exit(int) __asm__("_exit");
int uorc_timer(int, const long *, void *) __asm__("setitimer");
int uorc_msync(void *, unsigned long, int) __asm__("msync");
int uorc_prctl(int, unsigned long, unsigned long, unsigned long, unsigned long) __asm__("prctl");
int uorc_sigaction(int, const void *, void *) __asm__("sigaction");
int uorc_sigaltstack(const void *, void *) __asm__("sigaltstack");
unsigned long long uorc_stand(const char *, int);
{lift.MODEL_ASSERT if model is None else model_assert(model)}
static unsigned char uorc_arena[{SLOTS * WINDOW}] __attribute__((aligned(64)));
static int uorc_used = {ARENA};   /* the bytes of it this call has */
static unsigned long long uorc_r;
static int uorc_slot_reg[{SLOTS}] = {{{", ".join(["-1"] * SLOTS)}}}, uorc_slot_at[{SLOTS}], uorc_slot_end[{SLOTS}];
static int uorc_depth, uorc_sep, uorc_lost, uorc_recorded, uorc_stood, uorc_alone;   /* alone: a stand-in answers for every callee that is recorded */
static unsigned uorc_seed;
static const char *uorc_by;   /* the name of the last stand-in that answered */
/* The stack under the harness is marked before the call, each byte by its distance from the top and the call's number. The
   function's frame is laid there, so a local it never set still holds its marks, and so is told from one it set. Taken
   by aligned fours only: a byte alone is like its mark once in 256, four together once in 4294967296. What a local
   shares its place with may have been set before: such a byte is shown as set, which makes no claim, never a false one. */
static const unsigned char *uorc_low_mark, *uorc_top_mark;
static unsigned char uorc_mark(const unsigned char *p)
{{
	unsigned h = ((unsigned)(uorc_top_mark - p) + uorc_seed * 7919u) * 2654435761u;
	return (h ^ h >> 15) * 2246822519u >> 24;
}}
__attribute__((noinline)) static void uorc_paint(void)
{{
	volatile unsigned char room[{PAINT}];
	uorc_low_mark = (const unsigned char *)room;
	uorc_top_mark = uorc_low_mark + {PAINT};
	for (int i = 0; i < {PAINT}; i++) room[i] = uorc_mark(uorc_low_mark + i);
}}
/* The function is called from a little further down than the marks were laid from, so its frame lies wholly among them. */
static void uorc_keep(void *gap)
{{
	__asm__ volatile ("" :: "r"(gap));
}}
static void uorc_unset(const unsigned char *p, int n, unsigned char *unset)
{{
	for (int k = 0; k < n; k++) unset[k] = 0;
	for (int k = (int)(-(unsigned long)p & 3); k + 4 <= n; k += 4) {{
		int like = p + k >= uorc_low_mark && p + k + 4 <= uorc_top_mark;
		for (int j = k; like && j < k + 4; j++) like = ((const volatile unsigned char *)p)[j] == uorc_mark(p + j);
		for (int j = k; j < k + 4; j++) unset[j] = like;
	}}
}}
static int uorc_named(const char *a, const char *b)
{{
	while (*a && *a == *b) a++, b++;
	return *a == *b;
}}
/* A stand-in given a place its caller never set leaves something there, as the callee it stands for would: the caller reads
   it next. The record shows what was left, and the model is given the same. The record shows the bytes that
   changed, so no byte left is like its mark; one of a pointer may be, and its copy from before is made to differ. */
static void uorc_leave(const unsigned char *p, int n, const unsigned char *unset, unsigned char *was, int what)
{{
	volatile unsigned char *to = (volatile unsigned char *)p;
	for (int k = 0; what == 1 && k + 8 <= n; k += 8) {{
		int all = 1;
		for (int j = k; j < k + 8; j++) all &= unset[j];
		for (int j = k; all && j < k + 8; j++) to[j] = (unsigned long)uorc_arena >> 8 * (j - k) & 255, was[j] = ~to[j];
	}}
	for (int k = 0; what != 1 && k < n; k++) {{
		unsigned char mark = to[k], left = k % 4 ? 0 : mark * 31u >> 3 & (what == 63 ? 63 : 1);
		if (unset[k]) to[k] = left == mark ? left ^ 1 : left;
	}}
}}
/* What each call site says of its pointer arguments. A site begins before its arguments are computed and its recorder
   ends it, so a call among those arguments has a place of its own and neither takes nor clears the outer one's. */
static int uorc_at;
static const unsigned char *uorc_lo[{NESTED}][6];
static unsigned long uorc_n[{NESTED}][6];
static int uorc_site(void)
{{
	if (++uorc_at == {NESTED}) uorc_exit({TIME_EXIT});
	for (int k = 0; k < 6; k++) uorc_lo[uorc_at][k] = 0;
	return 0;
}}
static int uorc_span(int k, const unsigned char *lo, unsigned long n)
{{
	uorc_lo[uorc_at][k] = lo; uorc_n[uorc_at][k] = n;
	return 0;
}}
static int uorc_text(int k, unsigned long n)   /* the argument is the start of constant text of n bytes */
{{
	uorc_lo[uorc_at][k] = (const unsigned char *)1; uorc_n[uorc_at][k] = n;
	return 0;
}}
static const unsigned char *uorc_watch_at[{max([len(g) for g in named] + [1])}];   /* the globals the model names, and their bytes */
static int uorc_watch_n[{max([len(g) for g in named] + [1])}], uorc_watches, uorc_watched;
static void uorc_watch(const unsigned char *p, int n)
{{
	uorc_watch_at[uorc_watches] = p; uorc_watch_n[uorc_watches++] = n;
	uorc_watched += n;
}}
static void uorc_hold(unsigned char *held)
{{
	for (int k = 0; k < uorc_watches; k++)
		for (int i = 0; i < uorc_watch_n[k]; i++) *held++ = ((const volatile unsigned char *)uorc_watch_at[k])[i];
}}
static int uorc_moved(const unsigned char *held)
{{
	for (int k = 0; k < uorc_watches; k++)
		for (int i = 0; i < uorc_watch_n[k]; i++) if (*held++ != ((const volatile unsigned char *)uorc_watch_at[k])[i]) return 1;
	return 0;
}}
static int uorc_span_of(int k, const unsigned char *p, int fallback)
{{
	const unsigned char *lo = uorc_lo[uorc_at][k];
	unsigned long wide = uorc_n[uorc_at][k];
	if (lo == (const unsigned char *)1) return wide > {modelled.STACK_LIMIT} ? 0 : (int)wide;
	if (lo && p >= lo && p < lo + wide) {{
		unsigned long n = lo + wide - p;
		return n > {modelled.STACK_LIMIT} ? 0 : (int)n;
	}}
	return fallback;
}}
static int uorc_in_arena(const unsigned char *p)
{{
	return p >= uorc_arena && p < uorc_arena + uorc_used;
}}
/* Whether a pointer is the address of a stand-in handed in for a function (see uorc_through): the model has the same
   value, so a callee it is passed on to is recorded with the value, not with the bytes behind it. */
static int uorc_handed(const unsigned char *p)
{{
	return (unsigned long)p - {THROUGH}UL < 4096;
}}
/* Whether a pointer is into a global the model names, an empty one's start included: the model is given its address, so
   the value is recorded. A callee that writes a global is seen by uorc_moved. */
static int uorc_in_global(const unsigned char *p)
{{
	for (int k = 0; k < uorc_watches; k++)
		if (p >= uorc_watch_at[k] && p < uorc_watch_at[k] + (uorc_watch_n[k] ? uorc_watch_n[k] : 1)) return 1;
	return 0;
}}
/* The bytes of text at a pointer, its NUL included: 0 where there is no memory, no NUL in {TEXT_LIMIT} bytes, or where the bytes
   are of the sample memory, of a global the model names, or of the stack. */
static int uorc_text_at(const unsigned char *p)
{{
	if (uorc_in_arena(p) || uorc_in_global(p) || (p >= uorc_low_mark && p < uorc_top_mark)) return 0;
	for (int n = 0; n < {TEXT_LIMIT}; n++) {{
		if ((n == 0 || ((unsigned long)(p + n) & 4095) == 0) && uorc_msync((void *)((unsigned long)(p + n) & ~4095ul), 1, 1) != 0) return 0;
		if (!((const volatile unsigned char *)p)[n]) return n + 1;
	}}
	return 0;
}}
static int uorc_held(const unsigned char *from, int n, unsigned long at)
{{
	for (int i = 0; i + 8 <= n; i += 8) if (at - *(const volatile unsigned long *)(from + i) < 65536) return 1;
	return 0;
}}
/* Whether a pointer comes from the sample memory or from a global the model names, at most a struct's length on from one
   held there, and no memory is at it: the model has the same value, so the value is recorded. Any other may be of a frame
   or of constant data, which the model places elsewhere, and stays recorded by the bytes behind it. */
static int uorc_nowhere(const unsigned char *p)
{{
	unsigned long at = (unsigned long)p;
	int held = uorc_held(uorc_arena, uorc_used, at);
	for (int k = 0; k < uorc_watches; k++) held |= uorc_held(uorc_watch_at[k], uorc_watch_n[k], at);
	return held && uorc_msync((void *)(at & ~4095ul), 1, 1) != 0;   /* 1: MS_ASYNC, which fails where nothing is mapped */
}}
static void uorc_writes(const unsigned char *was)
{{
	for (int i = 0; i < uorc_used; ) {{
		if (uorc_arena[i] == was[i]) {{ i++; continue; }}
		int slot = 0;
		while (slot < {SLOTS} && uorc_slot_reg[slot] >= 0 && i >= uorc_slot_end[slot]) slot++;
		if (slot == {SLOTS} || uorc_slot_reg[slot] < 0 || i < uorc_slot_at[slot]) {{   /* the last: in front of a window */ uorc_printf("%soutside", uorc_sep ? "," : ""); uorc_sep = 1; return; }}
		uorc_printf("%s%d+%x=", uorc_sep ? "," : "", uorc_slot_reg[slot], i - uorc_slot_at[slot]);
		uorc_sep = 1;
		while (i < uorc_slot_end[slot] && uorc_arena[i] != was[i]) uorc_printf("%02x", uorc_arena[i++]);
	}}
}}
static void uorc_ptr_writes(int k, const unsigned char *was, const volatile unsigned char *now, int n)
{{
	for (int i = 0; i < n; ) {{
		if (now[i] == was[i]) {{ i++; continue; }}
		uorc_printf("%sa%d+%x=", uorc_sep ? "," : "", k, i);
		uorc_sep = 1;
		while (i < n && now[i] != was[i]) uorc_printf("%02x", now[i++]);
	}}
}}
/* No eight bytes hold an address of this program itself, as a few of a quiet call would: a call through such a pointer runs the
   harness's own code, and returns. Linked at 4 MB, it is below 16 MB; a number there is moved far above. The same rule as in fill. */
static void uorc_far(unsigned char *p, int n)
{{
	for (int i = 0; i + 8 <= n; i += 8)
		if (p[i + 2] >= 0x40 && !(p[i + 3] | p[i + 4] | p[i + 5] | p[i + 6] | p[i + 7])) ((volatile unsigned char *)p)[i + 3] = 0x7f;
}}
static void uorc_gfill(unsigned char *p, int n, unsigned seed, int writable)
{{
	unsigned x = seed * 2654435761u + 777u;
	if (!writable) return;
	for (int i = 0; i < n; i++) {{ x = x * 1103515245u + 12345u; ((volatile unsigned char *)p)[i] = uorc_seed % 4 == 3 && x >> 29 ? 0 : (x >> 16) & 255; }}
	uorc_far(p, n);
}}
static void uorc_low(unsigned char *p, const int *at, int n)
{{
	for (int i = 0; i < n; i++) ((volatile unsigned char *)p)[at[i]] &= 1;
}}
/* In the quiet calls a pointer in a global is null, as a list no one has added to is: its random bytes lead nowhere. */
static void uorc_empty(unsigned char *p, const int *at, int n)
{{
	for (int i = 0; i < n; i++) for (int k = 0; k < 8; k++) ((volatile unsigned char *)p)[at[i] + k] = 0;
}}
static void uorc_gshow(const unsigned char *p, const unsigned char *was, int n)
{{
	uorc_printf("g:%llx:", (unsigned long long)(unsigned long)p);
	for (int i = 0; i < n; i++) uorc_printf("%02x", was[i]);
	uorc_printf(":");
	for (int i = 0; i < n; i++) uorc_printf("%02x", ((const volatile unsigned char *)p)[i]);
	uorc_printf(" ");
}}
static void uorc_point(const int *p, int n, unsigned seed)
{{
	for (int k = 0; k < n; k++) {{
		int at = p[3 * k], target = p[3 * k + 1];
		unsigned long value = target == {NULL} || (p[3 * k + 2] && (seed * 7 + k * 3) % 8 == 0) ? 0 : (unsigned long)(uorc_arena + target);
		if (target == {NUL}) {{ ((volatile unsigned char *)uorc_arena)[at] = 0; continue; }}
		for (int i = 0; i < 8; i++) ((volatile unsigned char *)uorc_arena)[at + i] = value >> (8 * i) & 255;
	}}
}}
static void uorc_fill(unsigned seed, int used)
{{
	unsigned x = seed * 2654435761u + 12345u;
	uorc_seed = seed;
	uorc_used = used;
	for (int i = 0; i < used; i++) {{ x = x * 1103515245u + 12345u; uorc_arena[i] = seed % 4 == 3 && x >> 29 ? 0 : (x >> 16) & 255; }}
	uorc_far(uorc_arena, used);
}}
/* Constant text a function returned: the model places its own elsewhere, so it is shown by its bytes up to the NUL. */
static void uorc_show_text(const unsigned char *p)
{{
	int n = uorc_text_at(p);
	if (!n) return;
	uorc_printf(" ret-bytes:");
	for (int i = 0; i < n; i++) uorc_printf("%02x", ((const volatile unsigned char *)p)[i]);
}}
static void uorc_show(int text)
{{
	static const long none[4];
	uorc_timer(2, none, 0);   /* the call has returned: what is left is the harness's own */
	uorc_printf("%llu %llu ", uorc_r, (unsigned long long)uorc_arena);
	for (int i = 0; i < uorc_used; i++) uorc_printf("%02x", uorc_arena[i]);
	if (text) uorc_show_text((const unsigned char *)(unsigned long)uorc_r);
	uorc_printf("\\n");
	uorc_fflush(0);
	uorc_exit(0);
}}
/* A function no unit here defines, or in a call made again a recorded callee. Its stand-in answers by its name and the call's number alone, so the same question
   has the same answer; it writes nothing. The record says stub, and the model is told the same answer. */
__attribute__((used)) unsigned long long uorc_stand(const char *name, int answers)
{{
	static const long long ints[8] = {{0, 1, 0, -22, 1, 2, 64, 4096}};
	unsigned h = uorc_seed * 2654435761u + 2166136261u;
	for (const char *c = name; *c; c++) h = (h ^ (unsigned char)*c) * 16777619u;
	h = h >> 13 & 7;
	uorc_stood = 1;
	uorc_by = name;
	if (answers == 1) return ints[h];
	if (answers == 2) return h & 1;
	if (answers == 3) return 0;   /* a pointer to no object, or no result */
	uorc_printf("stub:%s ", name);
	uorc_fflush(0);
	uorc_exit({STUB_EXIT});
}}
/* The stand-in for a function the call is handed as an argument. It writes nothing. The first question it is asked is
   recorded; to the same question it gives the same answer, and to another the next number, which is how the other lane's
   driver answers from the one record (its Driver.lean). Where the next number is 2 it is no answer a _Bool has, so the
   call ends with no claim. So does one asked with an address of the stack or of this program outside the sample memory
   and the globals the model names: the model has another there. n: how many parameters it takes; the rest are 0. */
static unsigned long long uorc_asked[3];
static int uorc_askings;
static int uorc_same_there(unsigned long long v)
{{
	const unsigned char *p = (const unsigned char *)(unsigned long)v;
	return uorc_in_arena(p) || uorc_in_global(p) || uorc_msync((void *)((unsigned long)v & ~4095ul), 1, 1) != 0;
}}
__attribute__((used)) static unsigned long long uorc_through(unsigned long long a, unsigned long long b, unsigned long long c, unsigned long long n)
{{
	unsigned long long back = uorc_seed & 1;
	if (n < 1) a = 0;
	if (n < 2) b = 0;
	if (n < 3) c = 0;
	if (uorc_same_there(a) && uorc_same_there(b) && uorc_same_there(c)) {{
		if (!uorc_askings++) {{
			uorc_asked[0] = a; uorc_asked[1] = b; uorc_asked[2] = c;
			uorc_printf("call:%llx,%llx,%llx>%llx ", a, b, c, back);
		}}
		if (a == uorc_asked[0] && b == uorc_asked[1] && c == uorc_asked[2]) return back;
		if (!back) return 1;
	}}
	uorc_printf("stub:through-a-pointer ");
	uorc_fflush(0);
	uorc_exit({STUB_EXIT});
	return 0;
}}
/* Its addresses: one page at {THROUGH:#x}, asked for from the kernel itself, since a unit may have an mmap of its own. At each
   address, {THROUGH_STEP} apart: a jump over the address itself, the address, then the count into the fourth argument's
   register and a jump to the stand-in. Where the page cannot be had, a call through it crashes: no claim, as before. */
static void uorc_lay_through(void)
{{
	register long flags __asm__("r10") = 0x100022, none __asm__("r8") = -1, zero __asm__("r9") = 0;   /* private, anonymous, here and nowhere else */
	unsigned long got, to = (unsigned long)uorc_through;
	__asm__ volatile ("syscall" : "=a"(got) : "a"(9L), "D"({THROUGH}L), "S"(4096L), "d"(7L), "r"(flags), "r"(none), "r"(zero) : "rcx", "r11", "memory");
	if (got != {THROUGH}UL) return;
	for (unsigned long n = 0; n <= {THROUGH_MOST}; n++) {{
		volatile unsigned char *at = (volatile unsigned char *)({THROUGH}UL + {THROUGH_STEP} * n);
		unsigned long own = (unsigned long)at;
		at[0] = 0xeb; at[1] = 0x0e;
		for (int i = 2; i < 8; i++) at[i] = 0x90;
		for (int i = 0; i < 8; i++) at[8 + i] = own >> 8 * i & 255;
		at[16] = 0xb9; at[17] = n; at[18] = at[19] = at[20] = 0;   /* mov $n, %ecx */
		at[21] = 0x48; at[22] = 0xb8;   /* movabs $uorc_through, %rax */
		for (int i = 0; i < 8; i++) at[23 + i] = to >> 8 * i & 255;
		at[31] = 0xff; at[32] = 0xe0;   /* jmp *%rax */
	}}
}}
/* A crash says where, and ends the call, on a stack of its own, since the call's may be what ran out. It must not return:
   printing may have the heap grow over the address, and the call would then go on as if nothing had happened. */
static void uorc_crashed(int signal, const void *info, void *context)
{{
	uorc_printf(" fault:%d:%llx ", *(const int *)((const char *)info + 8), (unsigned long long)*(const unsigned long *)((const char *)info + 16));
	uorc_fflush(0);
	uorc_exit({CRASH_EXIT} + signal);
}}
static void uorc_catch(void)
{{
	static unsigned char room[65536] __attribute__((aligned(16)));
	static struct {{ void *at; int flags; unsigned long size; }} stack;   /* stack_t and struct sigaction, as x86-64 libc has them */
	static struct {{ void (*handler)(int, const void *, void *); unsigned long mask[16]; int flags; void (*restorer)(void); }} action;
	stack.at = room; stack.size = sizeof(room);
	action.handler = uorc_crashed;
	action.flags = (int)(0x80000000u | 0x08000000u | 4u);   /* SA_RESETHAND, SA_ONSTACK, SA_SIGINFO */
	uorc_sigaltstack(&stack, 0);
	uorc_sigaction(11, &action, 0);
	uorc_sigaction(7, &action, 0);
}}
static int uorc_child(void)
{{
	int status, pid;
	uorc_alone = 0;
again:
	status = 0;
	uorc_fflush(0);
	pid = uorc_fork();
	if (pid == 0) {{   /* a loop on sampled values may never end: SIGPROF ends the call, counted in processor time, so a busy machine does not */
		static const long limit[4] = {{0, 0, 0, {TIME_LIMIT}}};
		uorc_timer(2, limit, 0);
		return 1;
	}}
	uorc_waitpid(pid, &status, 0);
	if (status != 0 && !uorc_alone) {{   /* it may have died in a callee: once more, a stand-in answering for each */
		uorc_alone = 1;
		uorc_printf("!again! ");
		goto again;
	}}
	if (status != 0 && (status & 127) == 0 && ((status >> 8) & 255) == {STUB_EXIT}) {{ uorc_printf("!stopped!stub\\n"); uorc_fflush(0); }}
	else if (status != 0 && (status & 127) == 0 && ((status >> 8) & 255) == {TIME_EXIT}) {{ uorc_printf("!stopped!time\\n"); uorc_fflush(0); }}
	else if ((status & 127) == 0 && (((status >> 8) & 255) == {CRASH_EXIT} + 11 || ((status >> 8) & 255) == {CRASH_EXIT} + 7)) {{
		uorc_printf("!stopped!%d\\n", ((status >> 8) & 255) - {CRASH_EXIT}); uorc_fflush(0); }}
	else if (status != 0) {{ uorc_printf("!stopped!%d\\n", status & 127); uorc_fflush(0); }}   /* the call ended the process: a trap, as on a division by zero */
	return 0;
}}
{recorded}
{"".join(f"static const int {n}[] = {{{', '.join(str(int(v)) for e in pts for v in e)}}};" + chr(10) for pts, n in tables.items())}
int main(void)
{{
	uorc_prctl(4, 0, 0, 0, 0);   /* PR_SET_DUMPABLE off: a call that crashes is expected, and a core dump of each takes most of the time */
	uorc_catch();
	uorc_lay_through();
""".encode() + "\n".join(lines).encode() + b"\n\treturn 0;\n}\n"
    storage = "".join(f"__attribute__((weak)) __typeof__({w}) {w};\n" + f'__asm__(".hidden {w}");\n' if complete.get(w, True) else
                      f'__asm__(".pushsection .bss\\n.weak {w}\\n.hidden {w}\\n.balign 64\\n{w}: .zero {OPAQUE}\\n.popsection");\n'   # hidden: libc keeps its own stdout, which printf needs
                      for w in sorted(weak)).encode()   # a type the unit never completes has no C definition: raw storage stands in
    harness = (b"#define main uorc_original_main\nstatic int uorc_site(void);\nstatic int uorc_span(int, const unsigned char *, unsigned long);\nstatic int uorc_text(int, unsigned long);\n"
               b"#line 1 \"original.c\"\n" + source + b"\n" + storage + driver)
    import shlex
    given = " ".join(shlex.quote(f) for f in (flags if flags is not None else lift.DIALECT))
    link = " -no-pie" if flags is not None else ""
    script = (f"f=$(mktemp) && {{ {lift.clang()} {given} -O2 -w -x c - -o \"$f\"{link} || {{ rm -f \"$f\"; exit {COMPILE_FAILED}; }}; }} "
              f"&& \"$f\"; r=$?; rm -f \"$f\"; exit $r")
    stubbed = set()
    for _ in range(4):   # a link that names symbols nothing defines is tried again with storage for each
        for attempt in range(4):
            r = lift.shell(script, harness, cwd)
            if r.returncode == 0 or r.stdout or r.stderr.strip():
                break   # WSL itself did not start: ask again
            import time
            time.sleep(3)
        if r.returncode != COMPILE_FAILED or r.stdout:
            break
        twice = repeated(r.stderr.decode(errors="replace")) & set(stub)
        for n in twice:   # the file defines it in assembly, which its declarations do not show: that definition stands
            harness = harness.replace(stub.pop(n).encode(), b"")
        missing = undefined(r.stderr.decode(errors="replace")) - stubbed
        if not missing and not twice:
            break
        stubbed |= missing   # zeroed storage, not code: a call to one jumps into memory that does not run, and traps
        harness += "".join(f'__asm__(".pushsection .bss\\n.weak {m}\\n.balign 64\\n{m}: .zero {OPAQUE}\\n.popsection");\n'
                           for m in sorted(missing)).encode()
    if r.returncode == COMPILE_FAILED and not r.stdout:
        text = r.stderr.decode(errors="replace")
        errors = [ln for ln in text.splitlines() if ": error:" in ln or ln.startswith("error:") or "fatal error:" in ln or "undefined" in ln or ln.startswith("clang: error")]
        raise modelled.Refuse("harness", "does not compile: " + (errors or text.strip().splitlines()[-1:] or ["clang refused it and said nothing"])[0][:200])
    out = []
    for ln in r.stdout.decode().splitlines():
        # the two marks hold a "!", which no C name and no number does: a callee named scale_again is recorded as "scale_again:"
        ln = ln.rpartition("!again!")[2]   # the call was made again with stand-ins: what the first one recorded is dropped
        words = ln.split()
        if "!stopped!" in ln:   # the call ended the process: what it recorded before is lost with it, though a
            words = ["stopped:" + ln.rpartition("!stopped!")[2]]   # part may be here, where the records had filled the output's buffer
        imps, rest = [Imp(w) for w in words if w.startswith("imp:")], [w for w in words if not w.startswith(("imp:", "g:", "stub:", "ret-bytes:", "call:"))]
        imps += [Through(w) for w in words if w.startswith("call:")][:1]
        text = next((bytes.fromhex(w[10:]) for w in words if w.startswith("ret-bytes:")), None)
        shown = [(int(a, 16), bytes.fromhex(b), bytes.fromhex(c)) for _, a, b, c in (w.split(":") for w in words if w.startswith("g:"))]
        if len(rest) == 1 and rest[0].startswith("stopped:"):
            why = rest[0].split(":")[1]
            ended = STUB if why == "stub" else TIME if why in ("27", "time") else Crash(why)
            if isinstance(ended, Crash):
                ended.fault = fault_word(ln)
            out.append((ended, []))
        elif len(rest) == 3:
            out.append(((int(rest[0]), int(rest[1]), bytes.fromhex(rest[2]), shown, text), imps))
        else:
            UNFINISHED.append(f"a line of {len(rest)} words where 3 are read, after {len(out)} of {len(plans)} calls: {ln[:160]!r}")
            return None
    if r.returncode != 0 or len(out) != len(plans):
        UNFINISHED.append(f"exit {r.returncode}, {len(out)} of {len(plans)} calls read; it said: {r.stderr.decode(errors='replace').strip()[-300:]!r}")
        return None
    return out


def judge(machine, name, registers, base, before, result, after, signal=None, records=(), shown=(), text=None):
    """agree, differ or no claim for one call, as the other lane's driver judges it. shown: each global the model names,
    (address, bytes before, bytes after), in the order of its parameters. text: the constant text
    the original returned the address of, when it did."""
    if any(r.outside for r in records):
        return "no claim"   # a callee wrote where the recording keeps no window
    if modelled.INDIRECT.get(name):
        return "no claim"   # a call through a pointer: this checker does not yet give the model the callee's stand-in
    boundaries = modelled.BOUNDARIES.get(name)
    if modelled.GLOBALS.get(name) and not shown:
        return "no claim"   # the original stopped before its globals were shown
    if signal is not None and signal != 4 and modelled.BOUNDARIES.get(name):
        return "no claim"   # the original died (its stack ran out, or a callee faulted) and the calls it recorded died with it
    if signal in (STUB, TIME, 11):   # the original reached a function no unit here defines, or never returned, or crashed on an
        return "no claim"   # address no window holds: nothing to compare (the other lane's judge.lex, aCrashedOriginalIsNeverADifference)
    memory = {base + i: b for i, b in enumerate(before)}
    for address, was, _ in shown:
        memory.update({address + i: b for i, b in enumerate(was)})
    answer = machine.call(name, [a for a, _, _ in shown] + [memory, {}] + ([imports_for(records, registers, boundaries)] if boundaries else []) + [FUEL] + registers)
    if answer[0] == "Option.none":
        return "no claim"
    ran = answer[1]
    if after is None:   # the original stopped; an illegal instruction is a trap the model must also reach
        return "agree" if signal == 4 and ran[0] == "Ran.trapped" else "differ"
    if ran[0] != "Ran.returned":
        return "differ"
    then, value = ran[1], ran[2]
    placed = modelled.DATA_BASE <= value < modelled.STACK_BASE
    if placed and text is not None:   # each has its text at an address of its own: the same when the bytes are
        value = result if all(then.get(value + i) == b for i, b in enumerate(text)) else value
    elif placed:
        return "no claim"   # an address of constant data the model placed: the original's is elsewhere
    places = [(base, after)] + [(address, now) for address, _, now in shown]   # the arenas and the globals; a frame is the function's own
    wrong = {at + i for at, now in places for i, b in enumerate(now) if then.get(at + i) != b}
    if value == result and not wrong:
        return "agree"
    if value == result and all(any(made_address(then, a) for a in range(at - 7, at + 1)) for at in wrong):
        return "no claim"   # every byte that differs is of an address the model made up: the original's is elsewhere
    return "differ"


def made_address(memory, at):
    """Whether the eight bytes at an address hold one the model made: of its constant data or of a frame."""
    held = [memory.get(at + i) for i in range(8)]
    return None not in held and modelled.DATA_BASE <= int.from_bytes(bytes(held), "little") < 2 * modelled.STACK_BASE


def check(source_path, cwd, vectors=24, change=None, calls=None, compiler=None, flags=None, seen=None, emitted=None, part=None):
    """Per function of one C file: emitted or refused, and the calls that agree, differ or make no claim.
    change, when given, rewrites the emitted text first: a planted defect, to show that a differ is seen.
    calls, when given, is a folder that gets SYMBOL.calls per emitted function, for the other lane's compiled driver.
    seen, when given, is a list that gets each call as judged.
    compiler and flags, when given, are a unit's own compile command (a kbuild .o.cmd): the unit is read under them,
    and the harness is compiled from the same text as a user-space program (see harness_flags).
    part, when given, is (k, n): only every nth function of the file from the kth on is called, judged and returned, so a
    file with many can be compared in n runs. Every model is still read: one may call another."""
    kit = tools()
    if kit is None:
        raise RuntimeError("UORC_MODELLED does not name a folder holding evaluate.py and prelude.lex")
    evaluate, prelude = kit
    unit, functions = modelled.load(compiler or "clang", list(flags) if flags is not None else list(lift.DIALECT), source_path, cwd)
    rows, texts, plans, owners = [], [], [], []
    for node in functions:
        row = {"name": node["name"], "verdict": "refused", "cause": None, "agree": 0, "differ": 0, "no_claim": 0, "stubbed": 0, "stood": 0, "crashed": 0}
        rows.append(row)
        try:
            name, text, widths = modelled.emit(unit, node)
        except modelled.Refuse as r:
            row["cause"] = str(r)
            continue
        row["verdict"] = "emitted"
        texts.append(change(text) if change else text)
        if emitted is not None:
            emitted.append(texts[-1])   # the text evaluated, for a test that another command writes the same
        parms = [p for p in node.get("inner", []) if p.get("kind") == "ParmVarDecl"]
        pointers = [unit.type(p["type"]).kind == "ptr" for p in parms]
        booleans = [getattr(unit.type(p["type"]), "name", None) == "_Bool" for p in parms]
        takes = [handed(unit, p) if is_pointer else None for p, is_pointer in zip(parms, pointers)]
        for args in samples(node["name"], widths[1:], pointers, vectors, booleans):
            args = [a if n is None else THROUGH + THROUGH_STEP * n for a, n in zip(args, takes)]   # a function: the stand-in's address
            plans.append((node, widths[0], [(spelled(p), a) for p, a in zip(parms, args)]))
            owners.append((row, name))
    names = {r["name"] for r in rows if r["verdict"] == "emitted"}
    under = harness_flags(flags, source_path) if flags is not None else list(lift.DIALECT)
    text, placed, assembly, checks = preprocessed(compiler or "clang", under, source_path, cwd, names)

    def recording(never=()):
        source, recorded, cannot = recorders(unit, [placed[n] for n in sorted(names & set(placed))], names, text, never, checks)
        cannot.update({n: "a function not found in the preprocessed text" for n in names - set(placed)})
        if "bool" not in unit.types.typedefs:
            source = b"#define bool _Bool\n" + source   # as <stdbool.h> has it: a recorder may write the type by that name
        return source, recorded, cannot
    source, recorded, cannot = recording()
    for row in rows:
        if row["name"] in cannot:
            row["cause"] = "calls not recorded: " + cannot[row["name"]]
    counted = {id(row) for at, row in enumerate(rows) if part is None or at % part[1] == part[0]}
    kept = [(plan, owner) for plan, owner in zip(plans, owners) if plan[0]["name"] not in cannot and id(owner[0]) in counted]
    plans, owners = [p for p, _ in kept], [o for _, o in kept]
    named = [modelled.GLOBALS.get(name, []) for _, name in owners]
    flat, laid = [], {}
    for (node, _, args), gl in zip(plans, named):
        if node["id"] not in laid:   # the same for each call of a function
            parms = [p for p in node.get("inner", []) if p.get("kind") == "ParmVarDecl"]
            wanted, windows, low, points = pointed_at(unit, node), [], [], []
            for p, (_, value) in zip(parms, args):
                if value is not None:
                    continue
                to = unit.type(p["type"]).to
                start = (used_bytes(windows) if windows else 0) + (AHEAD if moves_back(node, p) else 0)
                size, narrow, targets = shape(unit, to, wanted) if to else (ARENA, [], [])
                windows.append((start, size))
                low += [start + o for o in narrow]
                points += [(start + o, target if target < 0 else start + target, may) for o, target, may in targets]
            laid[node["id"]] = (windows, low, [bools(unit, unit.globals[sym]["type"], size) if sym in unit.globals else [] for _, sym, _, size, _ in gl], points,
                                [[o for o, t in repeated_leaves(unit, unit.globals[sym]["type"], size) if t is not None] if sym in unit.globals else [] for _, sym, _, size, _ in gl])
        flat.append(laid[node["id"]])
    weak = {g["name"] for g in unit.globals.values() if g.get("storageClass") == "extern" and not g.get("init")}
    absent = unit.absent
    if flags is not None:   # a unit's headers declare far more than it uses: stub and give storage only to what a body names
        weak &= unit.referenced
        absent = (absent | unit.referenced) & unit.declared_only
    def run(source, recorded):
        return originals(source, plans, absent, recorded, [[(p, sym, i, n, w) for p, sym, i, n, w in gl] for gl in named], weak,
                        after_preprocessing(under) if flags is not None else None, cwd,
                        unit.types.model if flags is not None else None, {w: sized(unit, unit.globals[w]) for w in weak}, flat, {n: stands(unit, n) for n in absent})   # a function the file only declares gets a body that traps, so the file links
    try:
        answers = run(source, recorded)
    except modelled.Refuse as r:
        if "inline asm" not in str(r) or not assembly:
            raise
        # an inline function whose assembly needs a constant argument compiles only inside its caller: none is called by a recorder
        source, recorded, _ = recording(assembly)
        answers = run(source, recorded)
    if answers is None:
        raise RuntimeError("the compiled original did not finish the planned calls" + (": " + UNFINISHED[-1] if UNFINISHED else ""))
    machine = evaluate.Machine(evaluate.read_definitions(prelude_text(prelude) + "\n" + "\n".join(texts)))
    import sys
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 200000))
    base = next((a[0][1] for a in answers if isinstance(a[0], tuple)), 0)
    lines = {}
    for seed, ((node, bits, args), (row, name), (answer, records)) in enumerate(zip(plans, owners, answers)):
        result, _, after, shown, returned = answer if isinstance(answer, tuple) else (None, None, None, [], None)   # a signal: the original trapped
        windows, low, _, points, _ = flat[seed]
        slot, registers = 0, []
        for _, value in args:
            registers.append(base + windows[slot][0] if value is None else value)
            slot += value is None
        before = fill(seed, used_bytes(windows))
        for at in low:
            before[at] &= 1
        pointed(before, base, points, seed)
        signal = None if isinstance(answer, tuple) else answer
        verdict = judge(machine, name, registers, base, before, result, after, signal, records, shown, returned)
        row[verdict.replace(" ", "_")] += 1
        row["stubbed"] += signal == STUB   # of the no claims: the original reached a function no unit here defines
        row["crashed"] += isinstance(signal, Crash) and signal in (7, 11)   # of the no claims: the original crashed on the sample
        row["stood"] += any(r.kind == "stub" for r in records)   # of all calls: a stand-in answered for such a function
        if seen is not None:   # each call as judged, for `uorc prove` to state as a theorem
            seen.append({"function": node["name"], "definition": name, "verdict": verdict, "registers": registers, "base": base, "windows": windows,
                         "before": before, "after": after, "result": result, "shown": shown, "records": records})
        lines.setdefault(node["name"], []).append(calls_line(registers, windows, base, before, result, after, answer, records, shown, returned,
                                                             [value for p, (_, value) in zip([p for p in node.get("inner", []) if p.get("kind") == "ParmVarDecl"], args)
                                                              if unit.type(p["type"]).kind == "ptr"]))
    if calls:
        folder = pathlib.Path(calls)
        folder.mkdir(parents=True, exist_ok=True)
        for symbol, mine in lines.items():
            (folder / f"{symbol}.calls").write_bytes(("\n".join(mine) + "\n").encode())
    return [row for row in rows if id(row) in counted]


def calls_line(registers, spans, base, before, result, after, answer, records=(), shown=(), text=None, pointers=None):
    """One call in the form the other lane's driver reads (the header of its Driver.lean):
    `address rdi rsi rdx ret e0 regs window...`, hex without 0x; a window is one pointer argument's memory, before>after: spans gives each one's (start, bytes) in the arena.
    Then a word per recorded callee (imp:...), where the model names globals the word watched (each callee left them as they
    were, or its record is outside), and per global the model names, in its parameters' order:
    g:ADDRESS:BEFORE:AFTER, the global's address in the original and its bytes around the call. Then pre:ADDRESS:BEFORE:AFTER, the memory
    in front of a window whose pointer the function moves back from; fault:KIND:ADDRESS, where an original that crashed
    did so (see Crash); and ret-bytes:HEX, the constant text a returned pointer is the address of.
    pointers: per pointer argument, None, or the address of the stand-in handed in for a function: its window is the memory at
    that address (see through_window), and the first call made of it is among the records as call:a,b,c>ret."""
    regs = (registers + [0] * 6)[:6]
    trap = {8: "trap:fpe", 11: "trap:segv", 4: "trap:ill", STUB: "trap:stub", TIME: "trap:time"}.get(answer, "trap:segv") if after is None else None
    windows, sampled = [], iter(spans)
    for at in [None] * len(spans) if pointers is None else pointers:
        if at is not None:
            windows.append(through_window(at).hex() + ">" + through_window(at).hex())
            continue
        start, size = next(sampled)
        was = bytes(before[start:start + size]).hex()
        windows.append(was + ">" + (was if after is None else after[start:start + size].hex()))
    ahead = [(sum(a), b[0]) for a, b in zip([(0, 0)] + list(spans), spans) if sum(a) < b[0]]
    return " ".join(["0"] + [format(r, "x") for r in regs[:3]] + [trap or format(result, "x"), "0", ",".join(format(r, "x") for r in regs)] + windows
                    + [r.word for r in records] + (["watched"] if shown else []) + [f"g:{a:x}:{was.hex()}:{now.hex()}" for a, was, now in shown]
                    + [f"pre:{base + a:x}:{bytes(before[a:b]).hex()}:{(bytes(before[a:b]) if after is None else after[a:b]).hex()}" for a, b in ahead]
                    + ([f"fault:{answer.fault}"] if getattr(answer, "fault", None) else [])
                    + ([f"ret-bytes:{text.hex()}"] if text is not None else []))
