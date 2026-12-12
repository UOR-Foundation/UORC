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


def originals(source: bytes, plans, absent=()):
    """Run every planned call of the compiled original. plans: (function node, result bits, [(c type, value or None)])."""
    lines = []
    for seed, (node, bits, args) in enumerate(plans):
        slot, actual = 0, []
        for c_type, value in args:
            if value is None:
                actual.append(f"({c_type})uorc_arena[{slot}]")
                slot += 1
            else:
                actual.append(f"({c_type}){value}ULL")
        call = f"uorc_f_{node['name']}({', '.join(actual)})"   # through a volatile pointer: the compiled body runs, nothing is folded
        result = f"uorc_r = (unsigned long long)({lift.UNSIGNED[bits]})({call});" if bits else f"{call}; uorc_r = 0;"
        lines.append(f"\tif (uorc_child()) {{ uorc_fill({seed}); {result} uorc_show(); }}")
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
    rows = [ln.split() for ln in r.stdout.decode().splitlines()]
    if r.returncode != 0 or len(rows) != len(plans) or any(len(row) not in (1, 3) for row in rows):
        return None
    return [int(row[0].split(":")[1]) if len(row) == 1 else (int(row[0]), int(row[1]), bytes.fromhex(row[2])) for row in rows]


def judge(machine, name, registers, base, before, result, after):
    """agree, differ or no claim for one call."""
    memory = {base + i: b for i, b in enumerate(before)}
    answer = machine.call(name, [memory, {}, FUEL] + registers)
    if answer[0] == "Option.none":
        return "no claim"
    ran = answer[1]
    if ran[0] != "Ran.returned":
        return "differ"
    if after is None:
        return "differ"   # the model claims an answer for a call that stopped the original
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
    source = (pathlib.Path(cwd) / source_path).read_bytes()
    answers = originals(source, plans, unit.absent)   # a function the file only declares gets a body that traps, so the file links
    if answers is None:
        raise RuntimeError("the compiled original did not finish the planned calls")
    machine = evaluate.Machine(evaluate.read_definitions(prelude.read_text(encoding="utf-8") + "\n" + "\n".join(texts)))
    import sys
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 200000))
    base = next((a[1] for a in answers if isinstance(a, tuple)), 0)
    lines = {}
    for seed, ((node, bits, args), (row, name), answer) in enumerate(zip(plans, owners, answers)):
        result, _, after = answer if isinstance(answer, tuple) else (None, None, None)   # a signal: the original trapped, so only "no claim" is right
        slot, registers = 0, []
        for _, value in args:
            registers.append(base + ARENA * slot if value is None else value)
            slot += value is None
        before = fill(seed)
        row[judge(machine, name, registers, base, before, result, after).replace(" ", "_")] += 1
        lines.setdefault(node["name"], []).append(calls_line(registers, [v is None for _, v in args], base, before, result, after, answer))
    if calls:
        folder = pathlib.Path(calls)
        folder.mkdir(parents=True, exist_ok=True)
        for symbol, mine in lines.items():
            (folder / f"{symbol}.calls").write_bytes(("\n".join(mine) + "\n").encode())
    return rows


def calls_line(registers, pointers, base, before, result, after, answer):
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
    return " ".join(["0"] + [format(r, "x") for r in regs[:3]] + [trap or format(result, "x"), "0", ",".join(format(r, "x") for r in regs)] + windows)
