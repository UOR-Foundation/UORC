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

ARENA, SLOTS, FUEL = 64, 6, 1_000_000

# A kernel unit's flags that make code only a kernel can run or link: the harness is a user-space program,
# so these go and every -D, -I and -include stays, and the preprocessed text is the kernel's own.
KERNEL_ONLY = ("-ffreestanding", "-mno-red-zone", "-pg", "-mfentry", "-mskip-rax-setup", "-nostdlib", "-mrecord-mcount", "-mnop-mcount")
KERNEL_ONLY_PREFIX = ("-mcmodel=", "-mindirect-branch", "-mfunction-return", "-mretpoline", "-mharden-sls", "-fpatchable-function-entry",
                      "-fsanitize", "-mstack-protector-guard", "-fstack-protector", "-mpreferred-stack-boundary", "-mstack-alignment")
LIBC = {"printf", "fflush", "fork", "waitpid", "_exit", "main", "memcpy", "memset", "memmove", "memcmp"}   # the harness and the compiler call these
COMPILE_FAILED = 125
STUB, STUB_EXIT = "stub", 97   # a call that reached a function the harness only stubs; the exit status that says so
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


def undefined(text):
    """The symbols a failed link names as undefined, in GNU ld's words or lld's."""
    import re
    return set(re.findall(r"undefined reference to [`']([^'`]+)'", text)) | set(re.findall(r"undefined symbol: (\S+)", text))


def own(name):
    """A function as the harness reaches it: the source's main is renamed so the harness has its own."""
    return "uorc_original_main" if name == "main" else name


def harness_flags(flags, source):
    """The unit's flags for a user-space harness read from stdin: kernel-only code generation dropped, the source's own
    folder searched for its quoted includes as when clang reads the file itself."""
    kept = [f for f in flags if f not in KERNEL_ONLY and not f.startswith(KERNEL_ONLY_PREFIX)]
    return kept + ["-iquote", str(pathlib.PurePosixPath(source).parent)]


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
        self.args = [bytes.fromhex(a[1:]) if a.startswith("*") else int(a, 16) for a in args.split(",")]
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
                """same, other, or unknown: a span byte the model never wrote, with every present byte agreeing."""
                unknown = False
                for k in range(count):
                    want, got = r.args[k], args[k]
                    if not isinstance(want, bytes):
                        if want != got:
                            return "other"
                        continue
                    for i, b in enumerate(want):   # matched by the bytes at the model's own argument, never by its value
                        have = memory.get(got + i)
                        if have is None:
                            unknown = True
                        elif have != b:
                            return "other"
                return "unknown" if unknown else "same"
            verdicts = [(r, match(r)) for r in records if r.sym == sym]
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


def recorder_signature(unit, decl, name):
    """A recorder's declarator, every type written through __typeof__ so a function pointer, an array or a va_list
    reads as one type name, the same in the declaration placed before the caller and in the definition."""
    parms = [c for c in decl.get("inner", []) if c.get("kind") == "ParmVarDecl"]
    formals = ", ".join(f"__typeof__({p['type']['qualType']}) a{i}" for i, p in enumerate(parms)) or "void"
    return f"__typeof__({unit.types.result(decl['type']['qualType'])['c_type']}) uorc_rec_{name}({formals})"


def scalar_call(unit, decl):
    """Whether every parameter and the result of a callee are values the recorder prints as one number: integers,
    pointers, or a void result. A struct, a union or a float is not, and its calls cannot be recorded yet."""
    try:
        types = [unit.type(unit.types.result(decl["type"]["qualType"])["c_type"])]
        types += [unit.type(p["type"]) for p in decl.get("inner", []) if p.get("kind") == "ParmVarDecl"]
    except (modelled.Refuse, KeyError):
        return False   # a type the lift does not read, a float among them
    return all(t.kind in ("int", "ptr") or (t.kind == "void" and k == 0) for k, t in enumerate(types))


def recorders(unit, functions, emitted, source):
    """The source with each call an emitted function makes renamed to a recorder, and the recorders' C.
    Returns (source, recorders text, names of functions whose calls could not be recorded, with why)."""
    edits, wanted, cannot = [], {}, {}
    for node in functions:
        if node["name"] not in emitted:
            continue
        for n in modelled.walk(node):
            if n["kind"] != "CallExpr":
                continue
            f = n["inner"][0]
            while f.get("kind") in ("ImplicitCastExpr", "ParenExpr"):
                f = f["inner"][0]
            if f.get("kind") != "DeclRefExpr" or f["referencedDecl"]["kind"] != "FunctionDecl":
                continue
            name, begin = f["referencedDecl"]["name"], f["range"]["begin"]
            if name in modelled.INLINE:
                continue   # the model computes it in place: not a boundary, nothing to record
            decl = unit.decls.get(name)
            why = ("a call written inside a macro" if "spellingLoc" in begin or "offset" not in begin else
                   "a callee the file does not declare" if decl is None else
                   "a callee with no prototype or with variadic arguments" if decl.get("variadic") or "(" not in decl["type"]["qualType"]
                   or (decl["type"]["qualType"].endswith("()") and not any(c.get("kind") == "ParmVarDecl" for c in decl.get("inner", []))) else
                   "a callee that takes or returns a value the recorder cannot print (a struct, a union or a float)" if not scalar_call(unit, decl) else
                   "a function whose start is written inside a macro" if start(node) is None else None)
            if why:
                cannot[node["name"]] = why
                continue
            local = {n2["id"]: n2 for n2 in modelled.walk(node) if n2["kind"] in ("VarDecl", "ParmVarDecl")
                     and n2.get("storageClass") not in ("static", "extern")}
            spans = []
            for k, a in enumerate(n["inner"][1:]):   # the local object each pointer argument is taken from: the span runs to its end
                refs = {r["referencedDecl"]["id"]: r["referencedDecl"]["name"] for r in modelled.walk(a)
                        if r["kind"] == "DeclRefExpr" and r["referencedDecl"]["id"] in local}
                if len(refs) == 1 and "*" in a["type"]["qualType"]:
                    obj = next(iter(refs.values()))
                    spans.append(f"uorc_span({k}, (const unsigned char *)&({obj}), sizeof({obj}))")
            edits.append((begin["offset"], begin["tokLen"], (f"({', '.join(spans + [f'uorc_rec_{name}'])})" if spans else f"uorc_rec_{name}").encode()))
            wanted[name] = decl
            edits.append((start(node), 0, f"static {recorder_signature(unit, decl, name)};\n".encode()))
    for at, length, text in sorted(set(edits), key=lambda e: (-e[0], -e[1])):
        source = source[:at] + text + source[at + length:]
    parts = []
    for name, decl in sorted(wanted.items()):
        parms = [c for c in decl.get("inner", []) if c.get("kind") == "ParmVarDecl"]
        result = unit.types.result(decl["type"]["qualType"])
        rt = unit.type(result["c_type"])
        formals = ", ".join(f"__typeof__({p['type']['qualType']}) a{i}" for i, p in enumerate(parms)) or "void"
        actuals = ", ".join(f"a{i}" for i in range(len(parms)))
        keep = "" if rt.kind == "void" else f"__typeof__({result['c_type']}) r = "
        back = "0ULL" if rt.kind == "void" else f"(unsigned long long)({lift.UNSIGNED[rt.bits]})r"
        before, shown, after = [], [], []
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
            if size and t.to.split()[-1] in ("void", "char"):
                size = None   # a byte pointer may reach any length: one object of its type claims nothing
            # the span: to the end of the local object the caller took the pointer from, when the call site said which;
            # else one object of the pointed-at type; else none, and the record is outside
            before.append(f"const unsigned char *p{i} = (const unsigned char *)a{i}; int f{i} = a{i} && !uorc_in_arena(p{i});"
                          f" int n{i} = uorc_span_of({i}, p{i}, {size or 0}); unsigned char b{i}[{modelled.STACK_LIMIT}];"
                          f" if (f{i}) for (int k = 0; k < n{i}; k++) b{i}[k] = ((const volatile unsigned char *)p{i})[k];")   # volatile: an object never written is still read as it lies
            shown.append(f'if (f{i}) {{ if (!n{i}) {{ uorc_lost = 1; uorc_printf("{sep}*"); }} else {{ uorc_printf("{sep}*"); for (int k = 0; k < n{i}; k++) uorc_printf("%02x", b{i}[k]); }} }}'
                         f' else uorc_printf("{sep}%llx", (unsigned long long)(unsigned long)a{i});')
            after.append(f"if (f{i} && n{i}) uorc_ptr_writes({i}, b{i}, p{i}, n{i});")
        shown += [f'uorc_printf("{"" if len(parms) + k == 0 else ","}0");' for k in range(6 - len(parms))]   # a callee with no parameters starts with no comma
        parts.append(f"""static {recorder_signature(unit, decl, name)}
{{
	unsigned char was[{SLOTS * ARENA}];
	for (int i = 0; i < {SLOTS * ARENA}; i++) was[i] = uorc_arena[0][i];
	{' '.join(before)}
	uorc_span_clear();
	{keep}{name}({actuals});
	uorc_lost = 0;
	uorc_printf("imp:{name}:real:");
	{' '.join(shown)}
	uorc_printf(":");
	if (uorc_lost) uorc_printf("outside");
	else {{ uorc_sep = 0; uorc_writes(was); {' '.join(after)} }}
	uorc_printf(":%llx ", {back});
	return{'' if rt.kind == 'void' else ' r'};
}}
""")
    return source, "".join(parts), cannot



def fill(seed):
    """The bytes every arena holds before call number seed: the same rule in C and here."""
    x, out = (seed * 2654435761 + 12345) & 0xFFFFFFFF, []
    for _ in range(ARENA * SLOTS):
        x = (x * 1103515245 + 12345) & 0xFFFFFFFF
        out.append((x >> 16) & 0xFF)
    return out


def samples(name, widths, pointers, n):
    """Arguments for the integer parameters: small values first, so an index stays inside its arena, then each width's ends."""
    rnd, out = random.Random(name), []
    for r in range(n):
        args = []
        for i, bits in enumerate(widths):
            m = 1 << bits
            pool = [0, 1, 2, 3, 5, 7, m - 1, m // 2, m // 2 - 1, 31, 32, 33, 63, 64, m - 2, rnd.randrange(m)]
            args.append(None if pointers[i] else pool[(r + 5 * i) % len(pool)] if r < 16 else rnd.randrange(m))
        out.append(args)
    return out


def originals(source: bytes, plans, absent=(), recorded="", named=None, weak=(), flags=None, cwd=None, model=None, complete=None):
    """Run every planned call of the compiled original. plans: (function node, result bits, [(c type, value or None)]).
    named: per plan, the globals its model names [(parameter, symbol, internal, size, writable)]: each writable one is
    filled with seeded bytes first, and each is shown after the call as g:ADDRESS:BEFORE:AFTER. weak: globals the file
    declares and does not define, given storage here so it links."""
    lines = []
    complete = complete or {}
    named = named or [[] for _ in plans]
    for seed, ((node, bits, args), globals_) in enumerate(zip(plans, named)):
        slot, actual, mapping = 0, [], []
        for at, (c_type, value) in enumerate(args):
            if value is None:
                actual.append(f"({c_type})uorc_arena[{slot}]")
                mapping.append(f"uorc_slot_reg[{slot}] = {at};")
                slot += 1
            else:
                actual.append(f"({c_type}){value}ULL")
        call = f"uorc_f_{node['name']}({', '.join(actual)})"   # through a volatile pointer: the compiled body runs, nothing is folded
        result = f"uorc_r = (unsigned long long)({lift.UNSIGNED[bits]})({call});" if bits else f"{call}; uorc_r = 0;"
        before = " ".join(f"uorc_gfill((unsigned char *)&{sym}, {size}, {seed * 31 + k}, {int(writable)});"
                          f" unsigned char uorc_g{k}[{size}]; for (int i = 0; i < {size}; i++) uorc_g{k}[i] = ((volatile unsigned char *)&{sym})[i];"
                          for k, (_, sym, _, size, writable) in enumerate(globals_))
        after = " ".join(f"uorc_gshow((const unsigned char *)&{sym}, uorc_g{k}, {size});" for k, (_, sym, _, size, _) in enumerate(globals_))
        lines.append(f"\tif (uorc_child()) {{ uorc_fill({seed}); {before} {' '.join(mapping)} {result} {after} uorc_show(); }}")
    # a function the unit names and no unit here defines: reaching it says so and ends the call, which then tests nothing
    stubs = "".join(f'static const char uorc_sn_{k}[] __attribute__((used)) = "{n}";\n'
                    f'__asm__(".weak {n}\\n{n}: lea uorc_sn_{k}(%rip), %rdi\\n jmp uorc_stub_hit");\n'
                    for k, n in enumerate(sorted(set(absent) - LIBC)))
    opaque = "".join(f"static __typeof__({own(n)}) *volatile uorc_f_{n} = {own(n)};\n" for n in sorted({node["name"] for node, _, _ in plans}))
    driver = f"""
#undef main
{stubs}{opaque}int uorc_printf(const char *, ...) __asm__("printf");   /* libc by its own symbol: a unit may declare these otherwise */
int uorc_fflush(void *) __asm__("fflush");
int uorc_fork(void) __asm__("fork");
int uorc_waitpid(int, int *, int) __asm__("waitpid");
void uorc_exit(int) __asm__("_exit");
{lift.MODEL_ASSERT if model is None else model_assert(model)}
static unsigned char uorc_arena[{SLOTS}][{ARENA}] __attribute__((aligned(16)));
static unsigned long long uorc_r;
static int uorc_slot_reg[{SLOTS}] = {{{", ".join(["-1"] * SLOTS)}}};
static int uorc_sep, uorc_lost;
static const unsigned char *uorc_lo[6];
static unsigned long uorc_n[6];
static int uorc_span(int k, const unsigned char *lo, unsigned long n)
{{
	uorc_lo[k] = lo; uorc_n[k] = n;
	return 0;
}}
static void uorc_span_clear(void)
{{
	for (int k = 0; k < 6; k++) uorc_lo[k] = 0;
}}
static int uorc_span_of(int k, const unsigned char *p, int fallback)
{{
	if (uorc_lo[k] && p >= uorc_lo[k] && p < uorc_lo[k] + uorc_n[k]) {{
		unsigned long n = uorc_lo[k] + uorc_n[k] - p;
		return n > {modelled.STACK_LIMIT} ? 0 : (int)n;
	}}
	return fallback;
}}
static int uorc_in_arena(const unsigned char *p)
{{
	return p >= uorc_arena[0] && p < uorc_arena[0] + {SLOTS * ARENA};
}}
static void uorc_writes(const unsigned char *was)
{{
	for (int i = 0; i < {SLOTS * ARENA}; ) {{
		if (uorc_arena[0][i] == was[i]) {{ i++; continue; }}
		int slot = i / {ARENA};
		if (uorc_slot_reg[slot] < 0) {{ uorc_printf("%soutside", uorc_sep ? "," : ""); uorc_sep = 1; return; }}
		uorc_printf("%s%d+%x=", uorc_sep ? "," : "", uorc_slot_reg[slot], i % {ARENA});
		uorc_sep = 1;
		while (i < (slot + 1) * {ARENA} && uorc_arena[0][i] != was[i]) uorc_printf("%02x", uorc_arena[0][i++]);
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
static void uorc_gfill(unsigned char *p, int n, unsigned seed, int writable)
{{
	unsigned x = seed * 2654435761u + 777u;
	if (!writable) return;
	for (int i = 0; i < n; i++) {{ x = x * 1103515245u + 12345u; ((volatile unsigned char *)p)[i] = (x >> 16) & 255; }}
}}
static void uorc_gshow(const unsigned char *p, const unsigned char *was, int n)
{{
	uorc_printf("g:%llx:", (unsigned long long)(unsigned long)p);
	for (int i = 0; i < n; i++) uorc_printf("%02x", was[i]);
	uorc_printf(":");
	for (int i = 0; i < n; i++) uorc_printf("%02x", ((const volatile unsigned char *)p)[i]);
	uorc_printf(" ");
}}
static void uorc_fill(unsigned seed)
{{
	unsigned x = seed * 2654435761u + 12345u;
	for (int i = 0; i < {SLOTS * ARENA}; i++) {{ x = x * 1103515245u + 12345u; uorc_arena[0][i] = (x >> 16) & 255; }}
}}
static void uorc_show(void)
{{
	uorc_printf("%llu %llu ", uorc_r, (unsigned long long)uorc_arena);
	for (int i = 0; i < {SLOTS * ARENA}; i++) uorc_printf("%02x", uorc_arena[0][i]);
	uorc_printf("\\n");
	uorc_fflush(0);
	uorc_exit(0);
}}
__attribute__((used, noreturn)) void uorc_stub_hit(const char *name)
{{
	uorc_printf("stub:%s ", name);
	uorc_fflush(0);
	uorc_exit({STUB_EXIT});
}}
static int uorc_child(void)
{{
	int status = 0, pid;
	uorc_fflush(0);
	pid = uorc_fork();
	if (pid == 0) return 1;
	uorc_waitpid(pid, &status, 0);
	if (status != 0 && (status & 127) == 0 && ((status >> 8) & 255) == {STUB_EXIT}) {{ uorc_printf("stopped:stub\\n"); uorc_fflush(0); }}
	else if (status != 0) {{ uorc_printf("stopped:%d\\n", status & 127); uorc_fflush(0); }}   /* the call ended the process: a trap, as on a division by zero */
	return 0;
}}
{recorded}
int main(void)
{{
""".encode() + "\n".join(lines).encode() + b"\n\treturn 0;\n}\n"
    storage = "".join(f"__attribute__((weak)) __typeof__({w}) {w};\n" if complete.get(w, True) else
                      f'__asm__(".pushsection .bss\\n.weak {w}\\n.balign 64\\n{w}: .zero {OPAQUE}\\n.popsection");\n'
                      for w in sorted(weak)).encode()   # a type the unit never completes has no C definition: raw storage stands in
    harness = (b"#define main uorc_original_main\nstatic int uorc_span(int, const unsigned char *, unsigned long);\n"
               b"#line 1 \"original.c\"\n" + source + b"\n" + storage + driver)
    import shlex
    given = " ".join(shlex.quote(f) for f in (flags if flags is not None else lift.DIALECT))
    link = " -no-pie" if flags is not None else ""
    script = (f"f=$(mktemp) && {{ {lift.clang()} {given} -O2 -w -x c - -o \"$f\"{link} || {{ rm -f \"$f\"; exit {COMPILE_FAILED}; }}; }} "
              f"&& \"$f\"; r=$?; rm -f \"$f\"; exit $r")
    stubbed = set()
    for _ in range(3):   # a link that names symbols nothing defines is tried again with storage for each
        for attempt in range(4):
            r = lift.shell(script, harness, cwd)
            if r.returncode == 0 or r.stdout or r.stderr.strip():
                break   # WSL itself did not start: ask again
            import time
            time.sleep(3)
        if r.returncode != COMPILE_FAILED or r.stdout:
            break
        missing = undefined(r.stderr.decode(errors="replace")) - stubbed
        if not missing:
            break
        stubbed |= missing   # zeroed storage, not code: a call to one jumps into memory that does not run, and traps
        harness += "".join(f'__asm__(".pushsection .bss\\n.weak {m}\\n.balign 64\\n{m}: .zero {OPAQUE}\\n.popsection");\n'
                           for m in sorted(missing)).encode()
    if r.returncode == COMPILE_FAILED and not r.stdout:
        text = r.stderr.decode(errors="replace")
        errors = [ln for ln in text.splitlines() if ": error:" in ln or "fatal error:" in ln or "undefined" in ln or ln.startswith("clang: error")]
        raise modelled.Refuse("harness", "does not compile: " + (errors or ["clang refused it"])[0][:200])
    out = []
    for ln in r.stdout.decode().splitlines():
        words = ln.split()
        imps, rest = [Imp(w) for w in words if w.startswith("imp:")], [w for w in words if not w.startswith(("imp:", "g:", "stub:"))]
        shown = [(int(a, 16), bytes.fromhex(b), bytes.fromhex(c)) for _, a, b, c in (w.split(":") for w in words if w.startswith("g:"))]
        if len(rest) == 1 and rest[0].startswith("stopped:"):
            why = rest[0].split(":")[1]   # the call ended the process: what it recorded before is lost with it
            out.append((STUB if why == "stub" else int(why), []))
        elif len(rest) == 3:
            out.append(((int(rest[0]), int(rest[1]), bytes.fromhex(rest[2]), shown), imps))
        else:
            return None
    if r.returncode != 0 or len(out) != len(plans):
        return None
    return out


def judge(machine, name, registers, base, before, result, after, signal=None, records=(), shown=()):
    """agree, differ or no claim for one call, as the other lane's driver judges it. shown: each global the model names,
    (address, bytes before, bytes after), in the order of its parameters."""
    if any(r.outside for r in records):
        return "no claim"   # a callee wrote where the recording keeps no window
    if modelled.INDIRECT.get(name):
        return "no claim"   # a call through a pointer: this checker does not yet give the model the callee's stand-in
    boundaries = modelled.BOUNDARIES.get(name)
    if shown and boundaries:
        return "no claim"   # a callee may write a global, which the recording does not keep
    if modelled.GLOBALS.get(name) and not shown:
        return "no claim"   # the original stopped before its globals were shown
    if signal is not None and signal != 4 and modelled.BOUNDARIES.get(name):
        return "no claim"   # the original died (its stack ran out, or a callee faulted) and the calls it recorded died with it
    memory = {base + i: b for i, b in enumerate(before)}
    for address, was, _ in shown:
        memory.update({address + i: b for i, b in enumerate(was)})
    answer = machine.call(name, [a for a, _, _ in shown] + [memory, {}] + ([imports_for(records, registers, boundaries)] if boundaries else []) + [FUEL] + registers)
    if answer[0] == "Option.none":
        return "no claim"
    ran = answer[1]
    if signal == STUB:
        return "no claim"   # the original reached a function no unit here defines: the call tests nothing
    if after is None:   # the original stopped; an illegal instruction is a trap the model must also reach
        return "agree" if signal == 4 and ran[0] == "Ran.trapped" else "differ"
    if ran[0] != "Ran.returned":
        return "differ"
    then, value = ran[1], ran[2]
    if modelled.DATA_BASE <= value < modelled.STACK_BASE:
        return "no claim"   # an address of constant data the model placed: the original's is elsewhere
    same = value == result and all(then.get(base + i) == b for i, b in enumerate(after))   # the arenas; a frame is the function's own
    same = same and all(then.get(address + i) == b for address, _, now in shown for i, b in enumerate(now))
    return "agree" if same else "differ"


def check(source_path, cwd, vectors=24, change=None, calls=None, compiler=None, flags=None, seen=None, emitted=None):
    """Per function of one C file: emitted or refused, and the calls that agree, differ or make no claim.
    change, when given, rewrites the emitted text first: a planted defect, to show that a differ is seen.
    calls, when given, is a folder that gets SYMBOL.calls per emitted function, for the other lane's compiled driver.
    seen, when given, is a list that gets each call as judged.
    compiler and flags, when given, are a unit's own compile command (a kbuild .o.cmd): the unit is read under them,
    and the harness is compiled from the same text as a user-space program (see harness_flags)."""
    kit = tools()
    if kit is None:
        raise RuntimeError("UORC_MODELLED does not name a folder holding evaluate.py and prelude.lex")
    evaluate, prelude = kit
    unit, functions = modelled.load(compiler or "clang", list(flags) if flags is not None else list(lift.DIALECT), source_path, cwd)
    rows, texts, plans, owners = [], [], [], []
    for node in functions:
        row = {"name": node["name"], "verdict": "refused", "cause": None, "agree": 0, "differ": 0, "no_claim": 0, "stubbed": 0}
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
        for args in samples(node["name"], widths[1:], pointers, vectors):
            plans.append((node, widths[0], [(p["type"]["qualType"], a) for p, a in zip(parms, args)]))
            owners.append((row, name))
    source, recorded, cannot = recorders(unit, functions, {r["name"] for r in rows if r["verdict"] == "emitted"},
                                         (pathlib.Path(cwd) / source_path).read_bytes())
    for row in rows:
        if row["name"] in cannot:
            row["cause"] = "calls not recorded: " + cannot[row["name"]]
    kept = [(plan, owner) for plan, owner in zip(plans, owners) if plan[0]["name"] not in cannot]
    plans, owners = [p for p, _ in kept], [o for _, o in kept]
    named = [modelled.GLOBALS.get(name, []) for _, name in owners]
    weak = {g["name"] for g in unit.globals.values() if g.get("storageClass") == "extern" and not g.get("init")}
    absent = unit.absent
    if flags is not None:   # a unit's headers declare far more than it uses: stub and give storage only to what a body names
        weak &= unit.referenced
        absent = (absent | unit.referenced) & unit.declared_only
    answers = originals(source, plans, absent, recorded, [[(p, sym, i, n, w) for p, sym, i, n, w in gl] for gl in named], weak,
                        harness_flags(flags, source_path) if flags is not None else None, cwd,
                        unit.types.model if flags is not None else None, {w: sized(unit, unit.globals[w]) for w in weak})   # a function the file only declares gets a body that traps, so the file links
    if answers is None:
        raise RuntimeError("the compiled original did not finish the planned calls")
    machine = evaluate.Machine(evaluate.read_definitions(prelude_text(prelude) + "\n" + "\n".join(texts)))
    import sys
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 200000))
    base = next((a[0][1] for a in answers if isinstance(a[0], tuple)), 0)
    lines = {}
    for seed, ((node, bits, args), (row, name), (answer, records)) in enumerate(zip(plans, owners, answers)):
        result, _, after, shown = answer if isinstance(answer, tuple) else (None, None, None, [])   # a signal: the original trapped
        slot, registers = 0, []
        for _, value in args:
            registers.append(base + ARENA * slot if value is None else value)
            slot += value is None
        before = fill(seed)
        signal = None if isinstance(answer, tuple) else answer
        verdict = judge(machine, name, registers, base, before, result, after, signal, records, shown)
        row[verdict.replace(" ", "_")] += 1
        row["stubbed"] += signal == STUB   # of the no claims: the original reached a function no unit here defines
        if seen is not None:   # each call as judged, for `uorc prove` to state as a theorem
            seen.append({"function": node["name"], "definition": name, "verdict": verdict, "registers": registers, "base": base,
                         "before": before, "after": after, "result": result, "shown": shown, "records": records})
        lines.setdefault(node["name"], []).append(calls_line(registers, [v is None for _, v in args], base, before, result, after, answer, records, shown))
    if calls:
        folder = pathlib.Path(calls)
        folder.mkdir(parents=True, exist_ok=True)
        for symbol, mine in lines.items():
            (folder / f"{symbol}.calls").write_bytes(("\n".join(mine) + "\n").encode())
    return rows


def calls_line(registers, pointers, base, before, result, after, answer, records=(), shown=()):
    """One call in the form the other lane's driver reads (the header of its Driver.lean):
    `address rdi rsi rdx ret e0 regs window...`, hex without 0x; a window is one pointer argument's arena, before>after.
    Then a word per recorded callee (imp:...) and per global the model names, in its parameters' order:
    g:ADDRESS:BEFORE:AFTER, the global's address in the original and its bytes around the call."""
    regs = (registers + [0] * 6)[:6]
    trap = {8: "trap:fpe", 11: "trap:segv", 4: "trap:ill", STUB: "trap:stub"}.get(answer, "trap:segv") if after is None else None
    windows = []
    for at, is_pointer in enumerate(pointers):
        if is_pointer:
            start = registers[at] - base
            was = bytes(before[start:start + ARENA]).hex()
            windows.append(was + ">" + (was if after is None else after[start:start + ARENA].hex()))
    return " ".join(["0"] + [format(r, "x") for r in regs[:3]] + [trap or format(result, "x"), "0", ",".join(format(r, "x") for r in regs)] + windows
                    + [r.word for r in records] + [f"g:{a:x}:{was.hex()}:{now.hex()}" for a, was, now in shown])
