"""The refusal queue of a real project: every function routed under its file's own compile command.

`uorc lift` answers "is this function lifted", with vectors from the compiled original. A large
project asks an earlier question: which construct, built next, frees the most functions? This
module answers it by measurement. For every function it lists every cause that stops the lift, not
only the first, so each cause has two counts: the functions it touches, and the functions it alone
stops. The second is the work queue.

Nothing is lifted and no model text is kept: a row holds a function's name, place and causes. A
direct call is taken as a boundary, as the lift of compiled code takes it, so a function is charged
with its own causes and not its callees'. A function with no cause is run through the translator
itself, and what the translator refuses becomes its cause; one that passes is `translated`, which
claims only that the translator admitted it, not that anything was checked.
"""
from __future__ import annotations

import collections
import json
import os
import pathlib
import sys

from . import lift, modelled, signatures
from .blake3 import blake3_hex

# The node kinds the translator reads. Any other kind in a body is a cause named for the kind.
READ = {"CompoundStmt", "NullStmt", "ReturnStmt", "DeclStmt", "VarDecl", "ParmVarDecl", "FunctionDecl", "IfStmt", "BinaryOperator",
        "CompoundAssignOperator", "UnaryOperator", "ParenExpr", "ConstantExpr", "IntegerLiteral", "CharacterLiteral", "DeclRefExpr",
        "ImplicitCastExpr", "CStyleCastExpr", "ConditionalOperator", "CallExpr"}
STATEMENTS = {"ForStmt": "loop", "WhileStmt": "loop", "DoStmt": "loop", "BreakStmt": None, "ContinueStmt": None, "SwitchStmt": "switch",
              "CaseStmt": None, "DefaultStmt": None, "GotoStmt": "goto", "LabelStmt": "goto", "IndirectGotoStmt": "goto",
              "GCCAsmStmt": "inline assembly", "MSAsmStmt": "inline assembly", "StmtExpr": "statement expression",
              "CompoundLiteralExpr": "compound literal", "InitListExpr": "initializer list", "StringLiteral": "string literal",
              "VAArgExpr": "variadic argument read", "OffsetOfExpr": "offsetof", "UnaryExprOrTypeTraitExpr": "sizeof or alignof",
              "BinaryConditionalOperator": "conditional with omitted operand", "ArraySubscriptExpr": "read or write through a pointer",
              "FloatingLiteral": "float", "PredefinedExpr": "string literal", "ImplicitValueInitExpr": "initializer list",
              "AtomicExpr": "atomic builtin", "ChooseExpr": "compiler builtin: __builtin_choose_expr", "TypeOfExprType": None}
CASTS = {"LValueToRValue", "NoOp", "IntegralCast", "IntegralToBoolean", "FunctionToPointerDecay", "BuiltinFnToFnPtr"}


def causes_of(fn_node, types, kinds):
    """Every cause that stops the lift of one function, by reading its whole body once."""
    out, direct = set(), 0
    local = {n["id"] for n in lift.walk(fn_node) if n["kind"] in ("ParmVarDecl", "VarDecl")}

    def kind_of(t):
        s = t.get("desugaredQualType") or t["qualType"]
        if s not in kinds:
            d = types.describe(s, 1)
            kinds[s] = ("int128" if d["kind"] == "int" and d["bits"] == 128 else d["kind"], "volatile" in s.split())
        return kinds[s]

    def typed(k, volatile, where):
        if volatile:
            out.add("volatile object")
        if k == "float":
            out.add("float")
        elif k == "enum":
            out.add("enum")
        elif k in ("struct", "union"):
            out.add("struct or union value")
        elif k == "int128":
            out.add("integer over 64 bits")
        elif k in ("pointer", "array", "function-pointer") and where:
            out.add(f"pointer {where}" if k != "array" else f"array {where}")
        elif k == "other" and where:
            out.add(f"type the lift does not read, as a {where}")

    def visit(n, callee):
        nonlocal direct
        kind = n.get("kind")
        if kind is None:
            return
        if kind.endswith("Attr") or kind.endswith("Type") or kind.endswith("Comment"):
            return
        if kind in STATEMENTS:
            if STATEMENTS[kind]:
                out.add(STATEMENTS[kind])
        elif kind == "MemberExpr":
            out.add("read or write through a pointer" if n.get("isArrow") else "struct or union value")
        elif kind not in READ:
            out.add(f"node: {kind}")
        if kind == "FunctionDecl":
            if n.get("variadic"):
                out.add("variadic function")
            result = types.result(n["type"]["qualType"])
            k = "int128" if result["kind"] == "int" and result["bits"] == 128 else result["kind"]
            if k == "void":
                out.add("no result")
            typed(k, False, "result")
        elif kind in ("ParmVarDecl", "VarDecl"):
            typed(*kind_of(n["type"]), "parameter" if kind == "ParmVarDecl" else "local")
            if kind == "VarDecl" and n.get("storageClass") in ("static", "extern"):
                out.add("static or extern local")
        elif "type" in n and kind != "DeclRefExpr":
            typed(*kind_of(n["type"]), None)
        if kind == "DeclRefExpr":
            ref = n["referencedDecl"]
            if ref["kind"] == "FunctionDecl":
                if not callee:
                    out.add("function address as a value")
                elif ref.get("name", "").startswith("__builtin_"):
                    out.add(f"compiler builtin: {ref['name']}")
                else:
                    direct += 1
            elif ref["kind"] == "EnumConstantDecl":
                out.add("enum")
            elif ref["kind"] in ("VarDecl", "ParmVarDecl") and ref["id"] not in local:
                out.add("global variable")
        elif kind == "CallExpr":
            f = n["inner"][0]
            while f.get("kind") in ("ImplicitCastExpr", "ParenExpr"):
                f = f["inner"][0]
            is_direct = f.get("kind") == "DeclRefExpr" and f["referencedDecl"]["kind"] == "FunctionDecl"
            if not is_direct:
                out.add("call through a pointer")
            visit(n["inner"][0], is_direct)
            for a in n["inner"][1:]:
                visit(a, False)
            return
        elif kind == "UnaryOperator":
            op = n.get("opcode")
            if op == "*":
                out.add("read or write through a pointer")
            elif op == "&":
                out.add("address of an object")
            elif op in ("__real", "__imag", "__extension__"):
                out.add(f"node: UnaryOperator {op}") if op != "__extension__" else None
        elif kind == "BinaryOperator":
            op = n.get("opcode")
            if op in ("/", "%", "<<", ">>") and len(n.get("inner", [])) == 2:
                if lift.literal(n["inner"][1], lift.Ty("unsigned long", 64, False)) is None:
                    out.add("division by a variable" if op in ("/", "%") else "shift by a variable")
            elif op == ",":
                out.add("comma expression")
        elif kind in ("ImplicitCastExpr", "CStyleCastExpr") and n.get("castKind") not in CASTS:
            out.add(f"conversion: {n.get('castKind')}")
        for c in n.get("inner", []):
            visit(c, callee and kind in ("ImplicitCastExpr", "ParenExpr"))
    visit(fn_node, False)
    return out, direct


def unit(compiler, flags, source, cwd=None, headers=False):
    """The rows of one translation unit: a unit row, then one row per function defined in it."""
    cwd = cwd or os.getcwd()
    model = signatures.data_model(compiler, flags, cwd)
    types, places, rows, kinds, skipped = signatures.Types(model), signatures.Places(), {}, {}, 0
    lift.TYPEDEFS.clear()
    saved = dict(lift.INT_TYPES)
    lift.INT_TYPES.update({name: (bits, signed) for name, (bits, signed) in types.ints.items() if bits <= 64})
    lift.Lifter.boundary = True
    main = signatures.relative(source, cwd)
    unnamed, records, enums, constants = {}, {}, {}, {}
    try:   # the layouts the second emitter needs; without them it refuses each struct it meets, and says so
        found = signatures.layouts(signatures.run(compiler, flags + ["-w", "-fsyntax-only", "-Xclang", "-fdump-record-layouts-complete", source], cwd), types, {})
    except signatures.Refused:
        found = {}
    shared = modelled.Unit(types, modelled.Layouts(found, unnamed), enums, constants)
    try:
        for node, raw in signatures.top_level(compiler, flags + ["-w", "-fsyntax-only", "-Xclang", "-ast-dump=json", source], cwd):
            places.see(node, raw)
            kind = node.get("kind")
            if kind == "TypedefDecl":
                t = node["type"]
                under = t.get("desugaredQualType") or t["qualType"]
                types.typedefs[node["name"]] = lift.TYPEDEFS[node["name"]] = t["qualType"] if under == node["name"] else under
                owned = next((c.get("ownedTagDecl", {}).get("id") for c in node.get("inner", []) if c.get("ownedTagDecl")), None)
                if owned in records:
                    unnamed[records[owned]] = node["name"]
            elif kind == "RecordDecl" and not node.get("name") and node.get("_file"):
                records[node["id"]] = (os.path.basename(node["_file"]), node["_line"], node["_col"])
            elif kind == "EnumDecl":
                modelled.enums_of(node, enums, constants)
            elif kind == "VarDecl":
                modelled.see_global(shared.globals, node)
            elif kind == "FunctionDecl" and not node.get("isImplicit") and any(c.get("kind") == "CompoundStmt" for c in node.get("inner", [])):
                file = signatures.relative(node["_file"], cwd)
                if file != main and not headers:
                    skipped += 1
                    continue
                causes, calls = causes_of(node, types, kinds)
                if not causes:
                    try:
                        lift.translate(lift.Fn(file, node), {}, set())
                    except lift.Refuse as r:
                        causes = {"translator: " + r.detail}
                    except Exception as e:
                        causes = {f"translator defect: {type(e).__name__}"}
                try:   # the second emitter, over the shared model of memory: admitted, or the first thing that stops it
                    modelled.emit(shared, node)
                    stop = None
                except modelled.Refuse as r:
                    stop = r.cause
                except RecursionError:
                    stop = "too many paths"
                except Exception as e:
                    stop = f"emitter defect: {type(e).__name__}"
                rows[(node["name"], file)] = {
                    "row": "function", "name": node["name"], "file": file, "unit": main, "line": node["_line"],
                    "kappa": "blake3:" + blake3_hex(lift.question(file, node).encode()),
                    "verdict": "refused" if causes else "translated", "causes": sorted(causes), "direct_calls": calls,
                    "modelled": stop is None, "modelled_stop": stop}
    finally:
        lift.Lifter.boundary = False
        lift.INT_TYPES.clear()
        lift.INT_TYPES.update(saved)
    out = sorted(rows.values(), key=lambda r: (r["file"] or "", r["line"] or 0, r["name"]))
    head = {"row": "unit", "source": main, "data_model": model, "functions": len(out),
"translated": sum(r["verdict"] == "translated" for r in out), "modelled": sum(r["modelled"] for r in out),
            "header_functions_skipped": skipped}
    return [head] + out


def family(cause):
    """The construct a cause belongs to: one piece of lifter work frees a whole family, not one cause."""
    if cause.startswith(("pointer ", "array ")) or cause in ("read or write through a pointer", "address of an object", "string literal",
            "compound literal", "initializer list", "offsetof", "sizeof or alignof", "global variable", "static or extern local",
            "struct or union value") or cause.startswith("conversion: ") and "Float" not in cause:
        return "memory: pointers, structs, globals"
    if cause in ("call through a pointer", "function address as a value"):
        return "calls through pointers"
    if cause == "float" or "Float" in cause:
        return "float"
    if cause in ("division by a variable", "shift by a variable"):
        return "division or shift by a variable"
    if cause.startswith("compiler builtin") or cause == "atomic builtin":
        return "compiler builtins"
    if cause.startswith(("node: ", "translator", "type the lift")):
        return "not yet classified"
    return cause


def queue(function_rows):
    """The ranked queue: per family of causes and per cause, the functions it touches and the functions it alone stops; the latter first."""
    seen, any_, alone, total, translated = set(), collections.Counter(), collections.Counter(), 0, 0
    fam_any, fam_alone, stops, modelled_ = collections.Counter(), collections.Counter(), collections.Counter(), 0
    for r in function_rows:
        key = (r["name"], r["file"])
        if key in seen:
            continue   # a header's function met in a second unit is the same function
        seen.add(key)
        total += 1
        translated += r["verdict"] == "translated"
        modelled_ += bool(r.get("modelled"))
        if r.get("modelled_stop"):
            stops[r["modelled_stop"]] += 1
        for c in r["causes"]:
            any_[c] += 1
        if len(r["causes"]) == 1:
            alone[r["causes"][0]] += 1
        families = {family(c) for c in r["causes"]}
        for f in families:
            fam_any[f] += 1
        if len(families) == 1:
            fam_alone[min(families)] += 1
    rows = [{"row": "total", "functions": total, "translated": translated, "refused": total - translated, "modelled": modelled_}]
    rows += [{"row": "modelled_stop", "cause": c, "functions": n} for c, n in sorted(stops.items(), key=lambda x: (-x[1], x[0]))]
    rows += [{"row": "family", "family": f, "functions": n, "alone": fam_alone[f]}
             for f, n in sorted(fam_any.items(), key=lambda x: (-fam_alone[x[0]], -x[1], x[0]))]
    rows += [{"row": "cause", "cause": c, "functions": n, "alone": alone[c]} for c, n in sorted(any_.items(), key=lambda x: (-alone[x[0]], -x[1], x[0]))]
    return rows


def main(argv, out):
    """register (--cmd FILE.cmd)... | --cmds LIST | FILE.c  [--root DIR] [--out DIR] [--headers] [-- CLANG_FLAGS...]"""
    extra = []
    if "--" in argv:
        argv, extra = argv[:argv.index("--")], argv[argv.index("--") + 1:]
    opts, cmds, rest, i = {"root": None, "out": None, "cmds": None}, [], [], 0
    while i < len(argv):
        if argv[i] in ("--root", "--out", "--cmds") and i + 1 < len(argv):
            opts[argv[i][2:]], i = argv[i + 1], i + 2
        elif argv[i] == "--cmd" and i + 1 < len(argv):
            cmds.append(argv[i + 1])
            i += 2
        elif argv[i] == "--headers":
            opts["headers"], i = True, i + 1
        else:
            rest.append(argv[i])
            i += 1
    if opts["cmds"]:
        cmds += [ln.strip() for ln in open(opts["cmds"], encoding="utf-8") if ln.strip()]
    if bool(cmds) == bool(rest) or len(rest) > 1 or any(r.startswith("--") for r in rest) or (len(cmds) > 1 and not opts["out"]):
        return 64
    folder, summary, functions, failed = (pathlib.Path(opts["out"]) if opts["out"] else None), [], [], 0
    for cmd in cmds or [None]:
        try:
            compiler, flags, source = signatures.read_command(cmd) if cmd else ("clang", list(lift.DIALECT), rest[0].replace("\\", "/"))
            try:
                rows = unit(compiler, flags + extra, source, opts["root"], bool(opts.get("headers")))
            except signatures.Refused:
                raise
            except Exception as e:   # a defect of this tool: say where, and nothing of the unit's text
                import traceback
                at = traceback.extract_tb(e.__traceback__)[-1]
                raise signatures.Refused(f"internal: {type(e).__name__} at {os.path.basename(at.filename)}:{at.lineno} in {at.name}")
            functions += rows[1:]
            if folder:
                target = folder / (rows[0]["source"] + ".register.jsonl")
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(signatures.render(rows))
            else:
                out.write(signatures.render(rows))
            summary.append({"row": "summary", "cmd": cmd, "source": rows[0]["source"], "ok": True, "functions": rows[0]["functions"],
                            "translated": rows[0]["translated"], "header_functions_skipped": rows[0]["header_functions_skipped"]})
        except (signatures.Refused, OSError) as r:
            failed += 1
            summary.append({"row": "summary", "cmd": cmd, "source": None, "ok": False, "error": str(r)[:200]})
            if not folder:
                print(f"uorc register: {r}", file=sys.stderr)
    ranked = queue(functions)
    if folder:
        folder.mkdir(parents=True, exist_ok=True)
        (folder / "summary.jsonl").write_bytes(signatures.render(summary))
        (folder / "queue.jsonl").write_bytes(signatures.render(ranked))
        print(f"uorc register: {len(summary) - failed} of {len(summary)} units read; queue in {folder / 'queue.jsonl'}", file=sys.stderr)
    else:
        out.write(signatures.render(ranked))
    return 1 if failed else 0


def merge(argv, out):
    """queue DIR...  the ranked queue over every *.register.jsonl under the folders, for runs made in shards."""
    if not argv:
        return 64
    rows = []
    for folder in argv:
        for path in sorted(pathlib.Path(folder).rglob("*.register.jsonl")):
            rows += [r for r in map(json.loads, path.read_text(encoding="utf-8").splitlines()) if r["row"] == "function"]
    out.write(signatures.render(queue(rows)))
    return 0
