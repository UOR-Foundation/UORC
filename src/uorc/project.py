"""uorc project: every C file under a folder, as one LexLean project over the shared model of memory.

As `uorust project` does for a Cargo workspace, this writes a project and a register of what it holds:

- src/Lifted.lex.tex: the shared prelude (with kImport), then each function the memory emitter admits,
  file by file; file number n is unit n, so its names end in _u<n> and its frames and data have their own stretch;
- frontier.toml: every function, lifted (a definition was written) or refused with the first cause that stopped it;
- records.json: what the other lane's workspace.py reads about each lifted function;
- the other lane's project files (lexlean.toml and the rest), so `lexlean check` runs in the folder.

`--check` writes nothing: it says whether the folder is the current projection of the source.

Lifted means only that a definition was written and is part of the text lexlean check reads. Whether its calls
agree with the compiled original is `uorc agree`'s question, and no theorem is claimed here.
"""
from __future__ import annotations

import collections
import json
import os
import pathlib

from . import agree, lift, modelled

BS = chr(92)
HEAD = (BS + "begin{lexlean}{Lifted}\n" + BS + "useglossary{lexlean.std.nat@1.2.0}\n" + BS + "useglossary{uorc.titles@1.0.0}\n"
        + BS + "title{C functions lifted by machine}\n" + BS + "begin{semanticmodule}\n")
TAIL = BS + "end{semanticmodule}\n" + BS + "end{lexlean}\n"
COPIED = ("lakefile.toml", "lake-manifest.json", "lean-toolchain")   # lexlean.lock is written by `lexlean lock`, not here
LEXICON = """spec = "lexlean/lexicon/1"
package = "uorc.titles"
version = "1.0.0"
language = "1.2"
imports = ["lexlean.core@1.2.0", "lexlean.std.nat@1.2.0"]
"""
TITLE = """spec = "lexlean/entry/1"
id = "lifted"
category = "label-word"
surface_arity = 0
frame = "atom"

[denotation]
kind = "defined"
value = "(const lexlean.std.nat::nat)"

[[form]]
id = "lifted"
channel = "text"
surface = "C functions lifted by machine"
canonical_source = true
features = ["sentence-case", "singular"]
"""


def q(s):
    return json.dumps(str(s), ensure_ascii=False)


def files_under(src):
    root = pathlib.Path(src)
    return sorted(p.relative_to(root).as_posix() for p in root.rglob("*.c") if p.is_file())


def projection(src):
    """{relative path: bytes} of the project for the C under src."""
    kit = agree.tools()
    if kit is None:
        raise RuntimeError("UORC_MODELLED does not name the other lane's folder (prelude.lex, imports.lex, project/)")
    _, prelude = kit
    lane = prelude.parent
    bodies, records, rows = [], [], []
    for index, rel in enumerate(files_under(src)):
        try:
            unit, functions = modelled.load("clang", list(lift.DIALECT), rel, str(src))
        except Exception as e:   # the file does not compile as given: every function in it is unread
            rows.append({"function": None, "source": rel, "kind": "unread", "cause": "the file did not compile with the default flags",
                         "detail": str(e).splitlines()[0][:200] if str(e) else type(e).__name__})
            continue
        unit.at(index)
        for node in functions:
            row = {"function": node["name"], "source": rel, "line": node.get("_line")}
            try:
                name, text, widths = modelled.emit(unit, node, index)
            except modelled.Refuse as r:
                rows.append({**row, "kind": "refused", "cause": r.cause, "detail": r.detail})
                continue
            except RecursionError:
                rows.append({**row, "kind": "refused", "cause": "too many paths", "detail": ""})
                continue
            bodies.append(text)
            record = modelled.record(unit, node, name, text, widths, index)
            records.append(record)
            rows.append({**row, "kind": "lifted", "definition": name, "loops": record["loops"], "notes": record["notes"],
                         "globals": [g[0] for g in modelled.GLOBALS.get(name, [])], "calls": [b[0] for b in record["boundaries"]]})
    out = {"src/Lifted.lex.tex": (HEAD + agree.prelude_text(prelude) + "".join("\n" + b for b in bodies) + TAIL).encode()}
    out["frontier.toml"] = frontier(rows).encode()
    out["records.json"] = (json.dumps({"lifted": records}, indent=1, sort_keys=True) + "\n").encode()
    out.update(support(lane))
    return out, rows


def support(lane):
    """The project files beside the module: the other lane's Lean files, and lexlean.toml and the glossary renamed for UORC."""
    out = {}
    template = lane / "project"
    for name in COPIED:
        if (template / name).exists():
            out[name] = (template / name).read_bytes()
    config = (template / "lexlean.toml").read_text(encoding="utf-8")
    for a, b in (('name = "modelled-lifted"', 'name = "uorc-lifted"'), ('module_prefix = "KernelModelled"', 'module_prefix = "UorcModelled"'),
                 ('package = "modelled.titles"', 'package = "uorc.titles"'), ('path = "glossary/modelled.titles"', 'path = "glossary/uorc.titles"')):
        if a not in config:
            raise RuntimeError(f"the other lane's lexlean.toml no longer says {a}")
        config = config.replace(a, b)
    out["lexlean.toml"] = config.encode()
    out["glossary/uorc.titles/lexicon.toml"] = LEXICON.encode()
    out["glossary/uorc.titles/entries/lifted.toml"] = TITLE.encode()
    return out


def frontier(rows):
    kinds = collections.Counter(r["kind"] for r in rows)
    stops = collections.Counter(r["cause"] for r in rows if r["kind"] != "lifted")
    out = ["# What uorc project lifted: every function of the C it read, lifted (the memory emitter wrote a",
           "# definition, and lexlean check reads it) or refused with the first cause that stopped it.",
           "# Lifted is not agreed and not proved: `uorc agree` compares calls with the compiled original.",
           "", 'spec = "uorc/modelled-frontier/1"', "", "[lift]", f"functions = {sum(1 for r in rows if r['function'])}",
           f"lifted = {kinds['lifted']}", f"refused = {kinds['refused']}", f"unread_files = {kinds['unread']}"]
    for cause, n in sorted(stops.items(), key=lambda x: (-x[1], x[0])):
        out += ["", "[[construct]]", f"cause = {q(cause)}", f"functions = {n}"]
    for r in sorted(rows, key=lambda r: (r["source"], r["function"] or "")):
        out += ["", f"[[{r['kind']}]]"] + ([f"function = {q(r['function'])}"] if r["function"] else []) + [f"source = {q(r['source'])}"]
        if r["kind"] == "lifted":
            out += [f"definition = {q(r['definition'])}", f"loops = {r['loops']}",
                    "calls = [" + ", ".join(q(c) for c in r["calls"]) + "]", "globals = [" + ", ".join(q(g) for g in r["globals"]) + "]",
                    "notes = [" + ", ".join(q(n) for n in r["notes"]) + "]"]
        else:
            out += [f"cause = {q(r['cause'])}"] + ([f"detail = {q(r['detail'])}"] if r.get("detail") else [])
    return "\n".join(out) + "\n"


def main(argv, write):
    if len(argv) < 3 or argv[1] != "--out":
        return 64
    src, dest, check = argv[0], pathlib.Path(argv[2]), "--check" in argv[3:]
    files, rows = projection(src)
    lifted = sum(r["kind"] == "lifted" for r in rows)
    total = sum(1 for r in rows if r["function"])
    if check:
        stale = sorted(rel for rel, data in files.items() if not (dest / rel).exists() or (dest / rel).read_bytes() != data)
        if stale:
            write(f"{dest} is not the current projection: {', '.join(stale)}\n")
            return 1
        write(f"{dest} is the current projection ({lifted} of {total} functions lifted)\n")
        return 0
    for rel, data in files.items():
        path = dest / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    write(f"wrote {len(files)} files to {dest}: {lifted} of {total} functions lifted; run `lexlean lock` then `lexlean check` there\n")
    return 0
