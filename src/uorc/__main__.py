"""uorc: route, lift and register.

  python -m uorc route              answer one request read from stdin, as the model does
  python -m uorc lift PATH [OUT]    lift every function of the C files under PATH; write OUT/Lifted.lex.tex and OUT/frontier.toml
  python -m uorc signatures --cmd FILE.cmd | FILE.c [--root DIR] [--layouts] [--declared] [-- CLANG_FLAGS...]
                                   lift nothing: one JSON row per function (names, C types, widths, signedness) and, with
                                   --layouts, per struct a signature mentions, read from clang under the file's compile command
  python -m uorc register --cmd FILE.cmd | --cmds LIST | FILE.c [--root DIR] [--out DIR] [--headers] [-- CLANG_FLAGS...]
                                   lift nothing and keep no model text: per function, every cause that stops the lift,
                                   then the ranked queue of causes (functions touched, functions stopped by it alone)
  python -m uorc queue DIR...       the ranked queue over the *.register.jsonl files of earlier runs
  python -m uorc modelled FILE.c [--records FILE]
                                   write each function of FILE.c as a definition over the shared model of memory
                                   (values as UInt64, memory as a map of bytes); the prelude it names is not included
  python -m uorc agree FILE.c [--calls DIR]
                                   run each such definition against the original compiled by clang, on sampled calls,
                                   comparing the result and every byte of memory; needs UORC_MODELLED (see agree.py).
                                   --records and --calls write what the other lane's workspace.py and compiled driver read
  python -m uorc model              write UORC's own model in app/src from model/routes.toml and the C under fixtures/
"""
from __future__ import annotations

import pathlib
import re
import sys

from . import agree, census, lift, modelled, register, routes, signatures

ROOT = routes.ROOT


def write(path, text):
    path = pathlib.Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(text.encode("utf-8"))


def lifted_texts(source):
    rows, fns = lift.lift_tree(source)
    text, theorems = lift.render(fns)
    return rows, theorems, text, register.frontier(rows, pathlib.Path(source).name, lift.TARGET, " ".join(lift.DIALECT[1:]))


def lift_to(source, out):
    rows, theorems, text, frontier = lifted_texts(source)
    write(pathlib.Path(out) / "Lifted.lex.tex", text)
    write(pathlib.Path(out) / "frontier.toml", frontier)
    return rows, theorems


def model():
    table, requests = routes.load()
    text = routes.model_text(table)
    vectors, names = routes.vector_theorems(table, requests)
    write(ROOT / "app/src/Routes.lex.tex", text.replace("VECTORS", vectors))
    app = (ROOT / "model/App.lex.tex.in").read_text(encoding="utf-8")
    acceptance, longest = routes.acceptance_vectors(table, requests)
    app = (app.replace("ACCEPTANCE", acceptance).replace("REQUEST_MAX", str(routes.limit(table)))
           .replace("RESPONSE_MAX", str(longest)))
    write(ROOT / "app/src/App.lex.tex", app)
    rows, theorems, lifted, frontier = lifted_texts(ROOT / "fixtures")
    write(ROOT / "app/src/Lifted.lex.tex", lifted)
    write(ROOT / "frontier.toml", frontier)
    ids = (ROOT / "model/ids.toml").read_text(encoding="utf-8")
    head, tail = ids.split('id = "UC-09"', 1)
    tail = re.sub(r"theorems = \[[^\]]*\]", "theorems = [" + ", ".join(f'"{t}"' for t in theorems) + "]", tail, count=1)
    write(ROOT / "model/ids.toml", head + 'id = "UC-09"' + tail)
    n = sum(r["kind"] == "lifted" for r in rows)
    print(f"routes: {len(table)} routes, {len(names)} vector theorems, request limit {routes.limit(table)}")
    print(f"fixtures: {n} of {len(rows)} functions lifted, {len(theorems)} vector theorems")


def main(argv):
    if not argv or argv[0] in ("-h", "--help"):
        print(__doc__)
        return 0
    cmd = argv[0]
    if cmd == "route":
        table, _ = routes.load()
        sys.stdout.buffer.write(routes.answer(table, sys.stdin.buffer.read()))
        return 0
    if cmd == "lift" and len(argv) in (2, 3):
        rows, theorems = lift_to(argv[1], argv[2] if len(argv) == 3 else "out")
        kinds = {k: sum(r["kind"] == k for r in rows) for k in ("lifted", "residue", "foreign", "effect")}
        print(f"{len(rows)} functions: " + ", ".join(f"{v} {k}" for k, v in kinds.items()) + f"; {len(theorems)} vector theorems")
        return 0
    if cmd == "signatures":
        code = signatures.main(argv[1:], sys.stdout.buffer)
        if code == 64:
            print(__doc__, file=sys.stderr)
        return code
    if cmd in ("register", "queue"):
        code = (census.main if cmd == "register" else census.merge)(argv[1:], sys.stdout.buffer)
        if code == 64:
            print(__doc__, file=sys.stderr)
        return code
    if cmd == "modelled" and (len(argv) == 2 or (len(argv) == 4 and argv[2] == "--records")):
        import json
        unit, functions = modelled.load("clang", list(lift.DIALECT), argv[1].replace("\\", "/"), None)
        emitted, records = 0, []
        for index, node in enumerate(functions):
            try:
                name, text, widths = modelled.emit(unit, node)
                sys.stdout.write(text + "\n")
                records.append(modelled.record(unit, node, name, text, widths))
                emitted += 1
            except modelled.Refuse as r:
                print(f"refused {node['name']}: {r}", file=sys.stderr)
        if len(argv) == 4:
            write(argv[3], json.dumps({"lifted": records}, indent=1, sort_keys=True) + "\n")
        print(f"{emitted} of {len(functions)} functions emitted", file=sys.stderr)
        return 0
    if cmd == "agree" and (len(argv) == 2 or (len(argv) == 4 and argv[2] == "--calls")):
        rows = agree.check(argv[1].replace("\\", "/"), ".", calls=argv[3] if len(argv) == 4 else None)
        for r in rows:
            print(f"{r['name']}: " + (f"agree {r['agree']}, differ {r['differ']}, no claim {r['no_claim']}" if r["verdict"] == "emitted" else f"refused, {r['cause']}"))
        differ = sum(r["differ"] for r in rows)
        print(f"{sum(r['verdict'] == 'emitted' for r in rows)} of {len(rows)} functions emitted; calls: agree {sum(r['agree'] for r in rows)}, "
              f"differ {differ}, no claim {sum(r['no_claim'] for r in rows)}")
        return 1 if differ else 0
    if cmd == "model":
        model()
        return 0
    print(__doc__, file=sys.stderr)
    return 64


def entry():
    sys.exit(main(sys.argv[1:]))


if __name__ == "__main__":
    entry()
