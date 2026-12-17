"""uorc prove: each sampled call that agrees, stated as a theorem the verifier decides, and a register of verdicts.

`uorc agree` runs the compiled original and the model on the same bytes and compares them; the model there is run
by the other lane's small evaluator, which proves nothing. This states the same calls as LexLean theorems:

    the model, started on these bytes at these addresses with these registers, returns this value and leaves
    these bytes at these addresses

where every number on the right is the compiled original's, as it ran. `lexlean verify` then decides each one by
evaluation in Lean's kernel (`reflexivity{}`). A theorem that verifies is a fact about the model checked by the
kernel; together with the original's run it says the model and the original answer alike on that call. It says
nothing about any other call, and the original's side remains a run, not a proof.

As `uorust prove` does, verdicts are kept by the kappa of what was decided (the definition's text and the theorem's),
so a changed definition is a new question; a verify that runs out of memory or time decides nothing.

A function is not stated when its calls cross a boundary (the imports map is a map of functions, which a theorem
cannot write as a literal yet), go through a pointer, or none of its sampled calls agree.
"""
from __future__ import annotations

import json
import re
import pathlib

from . import agree, blake3, modelled, project

PER_FUNCTION = 4   # the first samples are the boundaries: equal values, the types' ends
FUEL = 65535       # numerals from 65,536 to 16,777,216 exhaust verify's memory (LexLean issue 694); a loop needing more is refused
STATED = 384       # the bytes of sample memory a theorem writes out, before the call and after
CALLBACKS = "(Map UInt64 (Fn (UInt64) (Fn (UInt64) (Fn (UInt64) (Fn (UInt64) (Fn (UInt64) (Fn (UInt64) UInt64)))))))"

HELPERS = """
definition{
  name: uorcSeen,
  parameters: [memory : (Map UInt64 UInt8), addresses : (List UInt64)],
  result: (Option (List UInt8)),
  body: (match addresses
    | List.nil => (ctor Option.some [(List UInt8)] (nil UInt8))
    | List.cons address rest => (match (prim map_lookup memory address : (Option UInt8))
      | Option.none => (ctor Option.none [(List UInt8)])
      | Option.some byte => (match (uorcSeen memory rest)
        | Option.none => (ctor Option.none [(List UInt8)])
        | Option.some bytes => (ctor Option.some [(List UInt8)] (cons byte bytes))))),
  axioms: [Quot.sound, propext],
  recursive_argument: addresses
}

definition{
  name: uorcAnswer,
  parameters: [ran : (Option Ran), addresses : (List UInt64)],
  result: (Option (List UInt8)),
  body: (match ran
    | Option.none => (ctor Option.none [(List UInt8)])
    | Option.some r => (match r
      | Ran.trapped => (ctor Option.none [(List UInt8)])
      | Ran.returned memory value => (match (uorcSeen memory addresses)
        | Option.none => (ctor Option.none [(List UInt8)])
        | Option.some bytes => (ctor Option.some [(List UInt8)] (cons (byteOf value (0 : UInt64)) (cons (byteOf value (1 : UInt64)) (cons (byteOf value (2 : UInt64)) (cons (byteOf value (3 : UInt64)) (cons (byteOf value (4 : UInt64)) (cons (byteOf value (5 : UInt64)) (cons (byteOf value (6 : UInt64)) (cons (byteOf value (7 : UInt64)) bytes)))))))))))),
  axioms: [Quot.sound, propext]
}
"""


def u64(v):
    return f"({v} : UInt64)"


def listed(items, t):
    out = f"(nil {t})"
    for item in reversed(items):
        out = f"(cons {item} {out})"
    return out


def memory_literal(entries):
    inner = ", ".join(f"{{key: {u64(a)}, value: ({b} : UInt8)}}" for a, b in sorted(entries.items()))
    return f"map_literal{{entries: [{inner}], key: UInt64, value: UInt8}}"


def statement(call):
    """(theorem name stem, statement text) of one agreeing call."""
    base, regs = call["base"], call["registers"]
    used = range(sum(call["windows"][-1]) if call["windows"] else 0)   # the memory each pointer argument names, and any in front of it
    before = {base + i: call["before"][i] for i in used}
    after = {base + i: call["after"][i] for i in used}
    for address, was, now in call["shown"]:
        before.update({address + i: b for i, b in enumerate(was)})
        after.update({address + i: b for i, b in enumerate(now)})
    addresses = sorted(after)
    callbacks = f"map_literal{{entries: [], key: UInt64, value: {CALLBACKS[len('(Map UInt64 '):-1]}}}"
    args = [u64(a) for a, _, _ in call["shown"]] + [memory_literal(before), callbacks, str(FUEL)] + [u64(r) for r in regs]
    model = f"({call['definition']} {' '.join(args)})"
    seen = listed([u64(a) for a in addresses], "UInt64")
    value = [(call["result"] >> (8 * k)) & 255 for k in range(8)]   # the result's bytes, least first, then each address's byte
    expected = f"(ctor Option.some [(List UInt8)] {listed([f'({b} : UInt8)' for b in value + [after[a] for a in addresses]], 'UInt8')})"
    return f"(uorcAnswer {model} {seen}) = {expected}"


def theorems(calls, per_function=PER_FUNCTION):
    """{definition: [(theorem name, text)]} for the first agreeing calls of each function that can be stated."""
    out, why = {}, {}
    for call in calls:
        name = call["definition"]
        if modelled.BOUNDARIES.get(name):
            why[name] = "its calls cross a boundary: the imports map cannot be written as a literal"
            continue
        if modelled.INDIRECT.get(name):
            why[name] = "it calls through a pointer"
            continue
        if call["verdict"] != "agree" or call["after"] is None:
            continue
        if sum(size for _, size in call["windows"]) > STATED:
            why[name] = f"its sample memory is over {STATED} bytes: too large to write as a literal"
            continue
        mine = out.setdefault(name, [])
        if len(mine) < per_function:
            theorem = f"{name}_call_{len(mine) + 1}"
            mine.append((theorem, "\ntheorem{\n  name: " + theorem + ",\n  parameters: [],\n  statement: (" + statement(call)
                         + "),\n  proof: reflexivity{},\n  axioms: [Quot.sound, propext]\n}\n"))
    for name in why:
        out.pop(name, None)
    return out, why


def kappa(text):
    return "blake3:" + blake3.blake3_hex(text.encode())


def projection(source, cwd, per_function=PER_FUNCTION):
    """{path: bytes}: a project holding the prelude, the definitions, the helpers and the theorems, and statements.json,
    one row per function: stated (with each theorem's name and the kappa of definition and theorem) or why not."""
    kit = agree.tools()
    if kit is None:
        raise RuntimeError("UORC_MODELLED does not name the other lane's folder (prelude.lex, imports.lex, project/)")
    _, prelude = kit
    calls = []
    rows = agree.check(source, cwd, seen=calls)
    unit, functions = modelled.load("clang", list(agree.lift.DIALECT), source, cwd)
    texts = {}
    for node in functions:
        try:
            name, text, _ = modelled.emit(unit, node)
            texts[name] = text
        except modelled.Refuse:
            pass
    stated, why = theorems(calls, per_function)
    register = []
    for row in rows:
        name = next((c["definition"] for c in calls if c["function"] == row["name"]), None)
        entry = {"function": row["name"], "definition": name}
        if row["verdict"] != "emitted":
            entry.update(kind="refused", cause=row["cause"])
        elif name in why:
            entry.update(kind="not stated", cause=why[name])
        elif name not in stated:
            entry.update(kind="not stated", cause="no sampled call agrees")
        else:
            entry.update(kind="stated", theorems=[{"name": t, "kappa": kappa(texts[name] + text)} for t, text in stated[name]])
        register.append(entry)
    body = "".join("\n" + texts[n] for n in texts) + HELPERS + "".join(text for n in stated for _, text in stated[n])
    out = {"src/Lifted.lex.tex": (project.HEAD + agree.prelude_text(prelude) + body + project.TAIL).encode(),
           "statements.json": (json.dumps({"spec": "uorc/statements/1", "fuel": FUEL, "functions": register}, indent=1, sort_keys=True) + "\n").encode()}
    out.update(project.support(prelude.parent))
    return out


def write(out_dir, files):
    for rel, data in files.items():
        path = pathlib.Path(out_dir) / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)


POLICY = re.compile(r"`(?:[\w.]+\.)?(\w+)` violates its \w+ axiom policy: observed \[([^\]]*)\]")
WHERE = re.compile(r"src/Lifted\.lex\.tex:(\d+)")


def block(text, name):
    """(start, end) of the declaration with this name in the module text, or None."""
    m = re.search(r"\n(?:definition|theorem)\{\n  name: " + re.escape(name) + r",\n", text)
    if not m:
        return None
    end = text.index("\n}\n", m.end()) + 3
    return m.start(), end


def owner(text, line):
    """The theorem whose lines hold this line of the module, or None."""
    offset = sum(len(x) + 1 for x in text.split("\n")[:line - 1])
    for m in re.finditer(r"\ntheorem\{\n  name: (\w+),\n", text):
        if m.start() <= offset < text.index("\n}\n", m.end()) + 3:
            return m.group(1)
    return None


def decide(folder, run, rounds=4):
    """Run the verifier over the project in folder until it accepts what is left, as `uorust prove` does: an axiom set the
    verifier reports is learned and the run repeated; a theorem a diagnostic points into is refused and taken out; a
    failure nothing points at decides nothing. run(folder) -> (exit code, text). Returns {theorem: (verdict, cause)}.
    Proved is said only of a theorem present in a run that exited 0."""
    module = pathlib.Path(folder) / "src/Lifted.lex.tex"
    statements = json.loads((pathlib.Path(folder) / "statements.json").read_text(encoding="utf-8"))
    left = {t["name"] for f in statements["functions"] if f["kind"] == "stated" for t in f["theorems"]}
    verdicts = {}
    for _ in range(rounds):
        code, out = run(folder)
        if code == 0:
            verdicts.update({t: ("proved", None) for t in left})
            return verdicts
        text = module.read_text(encoding="utf-8")
        changed = False
        for name, axioms in POLICY.findall(out):
            span = block(text, name)
            if span:
                old = text[span[0]:span[1]]
                new = re.sub(r"axioms: \[[^\]]*\]", f"axioms: [{axioms}]", old)
                if new != old:
                    text, changed = text[:span[0]] + new + text[span[1]:], True
        for line in sorted({int(n) for n in WHERE.findall(out)}, reverse=True):
            name = owner(text, line)
            if name in left:
                first = next((ln for ln in out.splitlines() if "error" in ln), out.strip().splitlines()[0] if out.strip() else "")
                verdicts[name] = ("refused", first[:200])
                left.discard(name)
                span = block(text, name)
                text, changed = text[:span[0]] + text[span[1]:], True
        if not changed:
            break
        module.write_text(text, encoding="utf-8", newline="\n")
    first = next((ln for ln in out.splitlines() if "error" in ln), "the verifier did not accept the project")
    verdicts.update({t: ("undecided", first[:200]) for t in left})
    return verdicts


def verifier(folder):
    """lexlean lock then lexlean verify --all in the folder, natively or inside WSL."""
    r = agree.lift.shell("lexlean lock >/dev/null && lexlean verify --all --color never", b"", str(folder))
    return r.returncode, (r.stdout + r.stderr).decode(errors="replace")


def main(argv, say):
    """prove FILE.c --out DIR [--per N] [--verify]"""
    if len(argv) < 3 or argv[1] != "--out":
        return 64
    source, dest = argv[0].replace("\\", "/"), pathlib.Path(argv[2])
    per = int(argv[argv.index("--per") + 1]) if "--per" in argv else PER_FUNCTION
    files = projection(source, ".", per)
    write(dest, files)
    rows = json.loads(files["statements.json"])["functions"]
    stated = [t for f in rows if f["kind"] == "stated" for t in f["theorems"]]
    say(f"wrote {dest}: {len(stated)} theorems over {sum(f['kind'] == 'stated' for f in rows)} of {len(rows)} functions; none decided yet\n")
    if "--verify" not in argv:
        say("run `uorc prove ... --verify` where Lean has the memory it needs (6 GB free or more)\n")
        return 0
    verdicts = decide(dest, verifier)
    kappas = {t["name"]: t["kappa"] for t in stated}
    record = [{"theorem": t, "kappa": kappas[t], "verdict": v, "cause": c} for t, (v, c) in sorted(verdicts.items())]
    (dest / "verdicts.json").write_text(json.dumps({"spec": "uorc/verdicts/1", "verdicts": record}, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    counts = {k: sum(r["verdict"] == k for r in record) for k in ("proved", "refused", "undecided")}
    say(f"proved {counts['proved']}, refused {counts['refused']}, undecided {counts['undecided']}\n")
    return 0 if counts["proved"] == len(record) else 1
