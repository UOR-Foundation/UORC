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
        self.word, self.args, self.ret = word, [int(a, 16) for a in args.split(",")], int(ret, 16)
        self.outside = writes == "outside"
        self.writes = []
        for part in ([] if self.outside or not writes else writes.split(",")):
            place, data = part.split("=")
            w, offset = place.split("+")
            self.writes.append((int(w), int(offset, 16), bytes.fromhex(data)))


def imports_for(records, registers, boundaries):
    """The imports map one call of the model is given: each callee answers what the original's callee did with the same
    arguments, its writes laid on the memory, or trapped when the original made no such call."""
    out = {}
    for sym, count, _ in boundaries:
        def answer(memory, args, sym=sym, count=count):
            for r in records:
                if r.sym == sym and all(r.args[k] == args[k] for k in range(count)):
                    after = dict(memory)
                    for w, offset, data in r.writes:
                        for i, b in enumerate(data):
                            after[registers[w] + offset + i] = b
                    return ("Option.some", ("Ran.returned", after, r.ret))
            return ("Option.some", ("Ran.trapped",))
        out[modelled.import_id(sym)] = lambda m, answer=answer: lambda a: lambda b: lambda c: lambda d: lambda e: lambda f: answer(m, [a, b, c, d, e, f])
    return out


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
            decl = unit.decls.get(name)
            why = ("a call written inside a macro" if "spellingLoc" in begin or "offset" not in begin else
                   "a callee the file does not declare" if decl is None else
                   "a callee with no prototype or with variadic arguments" if decl.get("variadic") or "(" not in decl["type"]["qualType"]
                   or (decl["type"]["qualType"].endswith("()") and not any(c.get("kind") == "ParmVarDecl" for c in decl.get("inner", []))) else None)
            if why:
                cannot[node["name"]] = why
                continue
            edits.append((begin["offset"], begin["tokLen"], f"uorc_rec_{name}".encode()))
            wanted[name] = decl
            edits.append((node["range"]["begin"]["offset"], 0, f"static __typeof__({name}) uorc_rec_{name};\n".encode()))
    for at, length, text in sorted(set(edits), key=lambda e: (-e[0], -e[1])):
        source = source[:at] + text + source[at + length:]
    parts = []
    for name, decl in sorted(wanted.items()):
        parms = [c for c in decl.get("inner", []) if c.get("kind") == "ParmVarDecl"]
        result = unit.types.result(decl["type"]["qualType"])
        rt = unit.type(result["c_type"])
        formals = ", ".join(f"{p['type']['qualType']} a{i}" for i, p in enumerate(parms)) or "void"
        actuals = ", ".join(f"a{i}" for i in range(len(parms)))
        shown = ",".join("%llx" for _ in range(6))
        values = ", ".join(f"(unsigned long long)({lift.UNSIGNED[unit.type(p['type']).bits]})a{i}" for i, p in enumerate(parms))
        values = ", ".join(filter(None, [values] + ["0ULL"] * (6 - len(parms))))
        keep = "" if rt.kind == "void" else f"{result['c_type']} r = "
        back = "0ULL" if rt.kind == "void" else f"(unsigned long long)({lift.UNSIGNED[rt.bits]})r"
        parts.append(f"""static {result['c_type']} uorc_rec_{name}({formals})
{{
	unsigned char was[{SLOTS * ARENA}];
	for (int i = 0; i < {SLOTS * ARENA}; i++) was[i] = uorc_arena[0][i];
	{keep}{name}({actuals});
	printf("imp:{name}:real:{shown}:", {values});
	uorc_writes(was);
	printf(":%llx ", {back});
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


def originals(source: bytes, plans, absent=(), recorded=""):
    """Run every planned call of the compiled original. plans: (function node, result bits, [(c type, value or None)])."""
    lines = []
    for seed, (node, bits, args) in enumerate(plans):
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
        lines.append(f"\tif (uorc_child()) {{ uorc_fill({seed}); {' '.join(mapping)} {result} uorc_show(); }}")
    stubs = "".join(f'__asm__(".weak {n}\\n{n}: ud2");\n' for n in sorted(set(absent) - {"printf", "fflush", "fork", "waitpid", "_exit", "main"}))
    opaque = "".join(f"static __typeof__({n}) *volatile uorc_f_{n} = {n};\n" for n in sorted({node["name"] for node, _, _ in plans}))
    driver = f"""
#undef main
{stubs}{opaque}int printf(const char *, ...);
int fflush(void *);
int fork(void);
int waitpid(int, int *, int);
void _exit(int);
{lift.MODEL_ASSERT}
static unsigned char uorc_arena[{SLOTS}][{ARENA}] __attribute__((aligned(16)));
static unsigned long long uorc_r;
static int uorc_slot_reg[{SLOTS}] = {{{", ".join(["-1"] * SLOTS)}}};
static void uorc_writes(const unsigned char *was)
{{
	int first = 1;
	for (int i = 0; i < {SLOTS * ARENA}; ) {{
		if (uorc_arena[0][i] == was[i]) {{ i++; continue; }}
		int slot = i / {ARENA};
		if (uorc_slot_reg[slot] < 0) {{ printf("%soutside", first ? "" : ","); return; }}
		printf("%s%d+%x=", first ? "" : ",", uorc_slot_reg[slot], i % {ARENA});
		first = 0;
		while (i < (slot + 1) * {ARENA} && uorc_arena[0][i] != was[i]) printf("%02x", uorc_arena[0][i++]);
	}}
}}
static void uorc_fill(unsigned seed)
{{
	unsigned x = seed * 2654435761u + 12345u;
	for (int i = 0; i < {SLOTS * ARENA}; i++) {{ x = x * 1103515245u + 12345u; uorc_arena[0][i] = (x >> 16) & 255; }}
}}
static void uorc_show(void)
{{
	printf("%llu %llu ", uorc_r, (unsigned long long)uorc_arena);
	for (int i = 0; i < {SLOTS * ARENA}; i++) printf("%02x", uorc_arena[0][i]);
	printf("\\n");
	fflush(0);
	_exit(0);
}}
static int uorc_child(void)
{{
	int status = 0, pid;
	fflush(0);
	pid = fork();
	if (pid == 0) return 1;
	waitpid(pid, &status, 0);
	if (status != 0) {{ printf("stopped:%d\\n", status & 127); fflush(0); }}   /* the call ended the process: a trap, as on a division by zero */
	return 0;
}}
{recorded}
int main(void)
{{
""".encode() + "\n".join(lines).encode() + b"\n\treturn 0;\n}\n"
    harness = b"#define main uorc_original_main\n#line 1 \"original.c\"\n" + source + driver
    script = f"f=$(mktemp) && {lift.clang()} {' '.join(lift.DIALECT)} -O2 -w -x c - -o \"$f\" && \"$f\"; r=$?; rm -f \"$f\"; exit $r"
    for attempt in range(4):
        r = lift.shell(script, harness)
        if r.returncode == 0 or r.stdout or r.stderr.strip():
            break   # WSL itself did not start: ask again
        import time
        time.sleep(3)
    out = []
    for ln in r.stdout.decode().splitlines():
        words = ln.split()
        imps, rest = [Imp(w) for w in words if w.startswith("imp:")], [w for w in words if not w.startswith("imp:")]
        if len(rest) == 1 and rest[0].startswith("stopped:"):
            out.append((int(rest[0].split(":")[1]), []))   # the call ended the process: what it recorded before is lost with it
        elif len(rest) == 3:
            out.append(((int(rest[0]), int(rest[1]), bytes.fromhex(rest[2])), imps))
        else:
            return None
    if r.returncode != 0 or len(out) != len(plans):
        return None
    return out


def judge(machine, name, registers, base, before, result, after, signal=None, records=()):
    """agree, differ or no claim for one call, as the other lane's driver judges it."""
    if any(r.outside for r in records):
        return "no claim"   # a callee wrote where the recording keeps no window
    memory = {base + i: b for i, b in enumerate(before)}
    boundaries = modelled.BOUNDARIES.get(name)
    answer = machine.call(name, [memory, {}] + ([imports_for(records, registers, boundaries)] if boundaries else []) + [FUEL] + registers)
    if answer[0] == "Option.none":
        return "no claim"
    ran = answer[1]
    if after is None:   # the original stopped; an illegal instruction is a trap the model must also reach
        return "agree" if signal == 4 and ran[0] == "Ran.trapped" else "differ"
    if ran[0] != "Ran.returned":
        return "differ"
    then, value = ran[1], ran[2]
    same = value == result and len(then) == len(after) and all(then.get(base + i) == b for i, b in enumerate(after))
    return "agree" if same else "differ"


def check(source_path, cwd, vectors=24, change=None, calls=None):
    """Per function of one C file: emitted or refused, and the calls that agree, differ or make no claim.
    change, when given, rewrites the emitted text first: a planted defect, to show that a differ is seen.
    calls, when given, is a folder that gets SYMBOL.calls per emitted function, for the other lane's compiled driver."""
    kit = tools()
    if kit is None:
        raise RuntimeError("UORC_MODELLED does not name a folder holding evaluate.py and prelude.lex")
    evaluate, prelude = kit
    unit, functions = modelled.load("clang", list(lift.DIALECT), source_path, cwd)
    rows, texts, plans, owners = [], [], [], []
    for node in functions:
        row = {"name": node["name"], "verdict": "refused", "cause": None, "agree": 0, "differ": 0, "no_claim": 0}
        rows.append(row)
        try:
            name, text, widths = modelled.emit(unit, node)
        except modelled.Refuse as r:
            row["cause"] = str(r)
            continue
        row["verdict"] = "emitted"
        texts.append(change(text) if change else text)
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
    answers = originals(source, plans, unit.absent, recorded)   # a function the file only declares gets a body that traps, so the file links
    if answers is None:
        raise RuntimeError("the compiled original did not finish the planned calls")
    machine = evaluate.Machine(evaluate.read_definitions(prelude_text(prelude) + "\n" + "\n".join(texts)))
    import sys
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 200000))
    base = next((a[0][1] for a in answers if isinstance(a[0], tuple)), 0)
    lines = {}
    for seed, ((node, bits, args), (row, name), (answer, records)) in enumerate(zip(plans, owners, answers)):
        result, _, after = answer if isinstance(answer, tuple) else (None, None, None)   # a signal: the original trapped
        slot, registers = 0, []
        for _, value in args:
            registers.append(base + ARENA * slot if value is None else value)
            slot += value is None
        before = fill(seed)
        signal = None if isinstance(answer, tuple) else answer
        row[judge(machine, name, registers, base, before, result, after, signal, records).replace(" ", "_")] += 1
        lines.setdefault(node["name"], []).append(calls_line(registers, [v is None for _, v in args], base, before, result, after, answer, records))
    if calls:
        folder = pathlib.Path(calls)
        folder.mkdir(parents=True, exist_ok=True)
        for symbol, mine in lines.items():
            (folder / f"{symbol}.calls").write_bytes(("\n".join(mine) + "\n").encode())
    return rows


def calls_line(registers, pointers, base, before, result, after, answer, records=()):
    """One call in the form the other lane's driver reads (the header of its Driver.lean):
    `address rdi rsi rdx ret e0 regs window...`, hex without 0x; a window is one pointer argument's arena, before>after."""
    regs = (registers + [0] * 6)[:6]
    trap = {8: "trap:fpe", 11: "trap:segv", 4: "trap:ill"}.get(answer, "trap:segv") if after is None else None
    windows = []
    for at, is_pointer in enumerate(pointers):
        if is_pointer:
            start = registers[at] - base
            was = bytes(before[start:start + ARENA]).hex()
            windows.append(was + ">" + (was if after is None else after[start:start + ARENA].hex()))
    return " ".join(["0"] + [format(r, "x") for r in regs[:3]] + [trap or format(result, "x"), "0", ",".join(format(r, "x") for r in regs)] + windows
                    + [r.word for r in records])
