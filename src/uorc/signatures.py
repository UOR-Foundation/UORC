"""The signature table: what the C source says about every function, for a lifter that has lost it.

A lift from compiled code (LLVM IR, machine code) sees positional parameters of some width and no
signedness. The source says more: each parameter's name, its C type, whether it is signed, what a
pointer points to, and where each field of a struct lies. This module lifts nothing. It asks clang,
under a file's own compile command, and writes one row per function, to be joined by name.

Nothing is assumed: the widths of short, int, long and pointers and the sign of char are read from
the compiler under the same flags, and what clang's AST does not state is written as null.

Output, JSON Lines in a stable order:
  {"row": "unit", ...}       the source, and the data model the compiler reports
  {"row": "function", ...}   one per function, sorted by file, line and name
  {"row": "struct", ...}     with layouts: one per struct or union a signature mentions, by name
"""
from __future__ import annotations

import codecs
import json
import os
import pathlib
import re
import shlex
import subprocess

from .lift import DIALECT

QUALIFIERS = ("const", "volatile", "restrict", "__restrict", "register", "_Atomic")
DROP_ALONE = ("-c", "-MD", "-MMD", "-MP", "-MG")
DROP_WITH_VALUE = ("-o", "-MF", "-MT", "-MQ")


class Refused(Exception):
    pass


def read_command(path):
    """The compiler, its flags and the source of a kbuild `.NAME.o.cmd` file (or any file holding one compile command)."""
    text = pathlib.Path(path).read_text(encoding="utf-8", errors="replace")
    m = re.search(r"^(?:saved)?cmd_\S+\s*:=\s*(.*)$", text, re.M)
    tokens = shlex.split(m.group(1) if m else text.strip().splitlines()[0])
    for stop in (";", "&&", "||", "|"):
        if stop in tokens:
            tokens = tokens[:tokens.index(stop)]
    if not tokens:
        raise Refused(f"{path}: no compile command")
    compiler, flags, source, skip = tokens[0], [], None, False
    for t in tokens[1:]:
        if skip:
            skip = False
        elif t in DROP_WITH_VALUE:
            skip = True
        elif t in DROP_ALONE or t.startswith(("-Wp,-MD", "-Wp,-MMD")):
            pass
        elif not t.startswith("-") and t.endswith((".c", ".i")):
            source = t
        else:
            flags.append(t)
    if source is None:
        raise Refused(f"{path}: the command compiles no C file")
    return compiler, flags, source


def first_error(text):
    """clang's first error line; "In file included from" lines only say where it was, so they are passed over."""
    lines = text.strip().splitlines()
    pick = next((ln for ln in lines if ": error:" in ln or ln.startswith("clang: error")), lines[0] if lines else "the compiler refused the file")
    return pick[:200]


def process(compiler, args, cwd, **kw):
    compiler = os.environ.get("UORC_CLANG", compiler)
    prefix = ["wsl", "-e"] if os.name == "nt" and not os.environ.get("UORC_CLANG") else []
    return prefix + [compiler] + args, {"cwd": cwd, **kw}


def run(compiler, args, cwd, stdin=b""):
    cmd, kw = process(compiler, args, cwd)
    for attempt in range(4):
        r = subprocess.run(cmd, input=stdin, capture_output=True, **kw)
        if r.returncode == 0 or cmd[0] != "wsl" or r.stderr.strip():
            break   # an answer from the compiler; a WSL that did not start says nothing on stderr, and is asked again
        import time
        time.sleep(3)
    if r.returncode != 0:
        raise Refused(first_error(r.stderr.decode(errors="replace")))
    return r.stdout.decode(errors="replace")


def data_model(compiler, flags, cwd):
    """The widths and the sign of char, as this compiler reports them under these flags."""
    macros = dict(re.findall(r"^#define (\w+) (.*)$", run(compiler, flags + ["-dM", "-E", "-x", "c", "-"], cwd), re.M))
    try:
        return {"short": 8 * int(macros["__SIZEOF_SHORT__"]), "int": 8 * int(macros["__SIZEOF_INT__"]),
                "long": 8 * int(macros["__SIZEOF_LONG__"]), "long_long": 8 * int(macros["__SIZEOF_LONG_LONG__"]),
                "pointer": 8 * int(macros["__SIZEOF_POINTER__"]), "char_signed": "__CHAR_UNSIGNED__" not in macros}
    except KeyError as e:
        raise Refused(f"the compiler does not report {e.args[0]}")


def top_level(compiler, args, cwd):
    """Each top-level declaration of clang's JSON AST, decoded one at a time, so memory holds one declaration, not the unit."""
    cmd, kw = process(compiler, args, cwd)
    import tempfile
    errors = tempfile.TemporaryFile()
    p = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=errors, **kw)
    decode, parse, buf, pos, started, eof = codecs.getincrementaldecoder("utf-8")("replace"), json.JSONDecoder(), "", 0, False, False

    def more():
        nonlocal buf, pos, eof
        chunk = p.stdout.read(1 << 22)
        eof = not chunk
        buf, pos = buf[pos:] + decode.decode(chunk, final=eof), 0
    try:
        while True:
            if not started:
                i = buf.find('"inner": [')
                if i < 0:
                    if eof:
                        break
                    more()
                    continue
                pos, started = i + len('"inner": ['), True
            while pos < len(buf) and buf[pos] in " \t\r\n,":
                pos += 1
            if pos >= len(buf):
                if eof:
                    break
                more()
                continue
            if buf[pos] == "]":
                break
            try:
                node, end = parse.raw_decode(buf, pos)
            except json.JSONDecodeError:
                if eof:
                    raise Refused("clang's AST ended inside a declaration")
                more()
                continue
            raw, pos = buf[pos:end], end
            yield node, raw
    finally:
        p.stdout.close()
        code = p.wait()
        errors.seek(0)
        err = errors.read().decode(errors="replace")
        errors.close()
    if code != 0:
        raise Refused(first_error(err))


PLACE = re.compile(r'"includedFrom": \{\s*"file": "(?:[^"\\\\]|\\\\.)*"|"file": "((?:[^"\\\\]|\\\\.)*)"|"line": (\d+)')


class Places:
    """clang prints a file or a line only where it changes. A declaration's own place is the last one printed
    before it, changed by what its `loc` prints; the place after it is the last one its text prints, which is
    found in the text itself, so no body is walked."""

    def __init__(self):
        self.file, self.line = None, None

    def own(self, loc):
        for part in (loc.get("spellingLoc"), loc.get("expansionLoc"), None if "spellingLoc" in loc else loc):
            if part:
                self.file, self.line = part.get("file", self.file), part.get("line", self.line)
        return self.file, self.line, (loc.get("expansionLoc") or loc).get("col")

    def after(self, raw):
        file = line = None
        for m in PLACE.finditer(raw):
            if m.group(1) is not None:
                file = m.group(1)
            elif m.group(2) is not None:
                line = m.group(2)
        if file is not None:
            self.file = json.loads('"' + file + '"')
        if line is not None:
            self.line = int(line)

    def see(self, node, raw):
        if isinstance(node.get("loc"), dict):
            node["_file"], node["_line"], node["_col"] = self.own(node["loc"])
        self.after(raw)


class Types:
    def __init__(self, model):
        self.model, self.typedefs = model, {}
        m = model
        self.ints = {"char": (8, m["char_signed"]), "signed char": (8, True), "unsigned char": (8, False),
                     "short": (m["short"], True), "unsigned short": (m["short"], False), "int": (m["int"], True),
                     "unsigned int": (m["int"], False), "long": (m["long"], True), "unsigned long": (m["long"], False),
                     "long long": (m["long_long"], True), "unsigned long long": (m["long_long"], False),
                     "__int128": (128, True), "unsigned __int128": (128, False)}

    @staticmethod
    def plain(s):
        return " ".join(w for w in s.split() if w not in QUALIFIERS)

    def canonical(self, s):
        """s with its typedefs resolved, outermost first; a pointer keeps its pointee as written."""
        s, seen = self.plain(s), set()
        while s in self.typedefs and s not in seen:
            seen.add(s)
            s = self.plain(self.typedefs[s])
        return s

    def describe(self, c_type, depth=0):
        s = self.canonical(c_type)
        out = {"c_type": c_type, "canonical": s, "kind": "other", "bits": None, "signed": None}
        tag = s.split(" ")[0] in ("struct", "union", "enum")
        if "(*" in s or (s.endswith(")") and not tag):
            out.update(kind="function-pointer", bits=self.model["pointer"])
        elif s.endswith("]"):
            out.update(kind="array")
        elif s.endswith("*"):
            raw = c_type.strip()
            while raw.split() and raw.split()[-1] in QUALIFIERS:
                raw = " ".join(raw.split()[:-1])
            target = raw[:-1].strip() if raw.endswith("*") else s[:-1].strip()
            out.update(kind="pointer", bits=self.model["pointer"], pointee_const="const" in target.split())
            if depth == 0:
                out["pointee"] = self.describe(" ".join(w for w in target.split() if w not in QUALIFIERS), 1)
            else:
                out["pointee_c_type"] = target
        elif s in self.ints:
            out.update(kind="int", bits=self.ints[s][0], signed=self.ints[s][1])
        elif s == "_Bool":
            out.update(kind="bool", bits=8, signed=False)
        elif s in ("float", "double", "long double"):
            out.update(kind="float", bits={"float": 32, "double": 64}.get(s))
        elif s == "void":
            out.update(kind="void", bits=0)
        elif tag:
            out.update(kind=s.split(" ")[0])
        return out

    def result(self, function_type):
        """The result type of a function type as clang writes it, `RESULT (PARAMETERS)`."""
        i, depth = function_type.find("("), 0
        for j in range(i, len(function_type)):
            depth += {"(": 1, ")": -1}.get(function_type[j], 0)
            if depth == 0:
                break
        if i < 0 or j != len(function_type) - 1:
            return {"c_type": function_type, "canonical": function_type, "kind": "other", "bits": None, "signed": None}
        return self.describe(function_type[:i].strip())


def mentioned(t, into):
    """The structs and unions a described type names, itself or behind one pointer."""
    for d in (t, t.get("pointee") or {}):
        if d.get("kind") in ("struct", "union"):
            into.add(d["canonical"])


def layouts(text, types, unnamed, tagged=None):
    """clang's record layouts, each as its fields with offsets in bits; nested members keep the whole path as their name.
    tagged: a typedef of a struct with no tag, by its name, to that struct's name ("struct counter_t"): laid out late,
    clang prints such a struct under the typedef's name alone."""
    out, unlike = {}, set()
    for block in text.split("*** Dumping AST Record Layout")[1:]:
        lines = [re.match(r"\s*(\d+)(?::(\d*)-(\d*))?\s\|\s( *)(.*)$", ln) for ln in block.splitlines()]
        lines = [m for m in lines if m]
        size = re.search(r"\[sizeof=(\d+)(?:, dsize=\d+)?, align=(\d+)", block)
        if not lines or not size:
            continue
        name = lines[0].group(5).strip()
        m = re.match(r"(struct|union) \((?:unnamed|anonymous) at (.*):(\d+):(\d+)\)$", name)
        if m:
            alias = unnamed.get((os.path.basename(m.group(2)), int(m.group(3)), int(m.group(4))))
            name = f"{m.group(1)} {alias}" if alias else name
        name = place_name((tagged or {}).get(name, name))
        fields, path = [], []
        for ln in lines[1:]:
            level, text_ = max(1, len(ln.group(4)) // 2), ln.group(5)
            if text_.endswith(" ") or " " not in text_.strip():
                c_type, field = text_.strip(), ""   # clang ends the line with a space where a member has no name
            else:
                c_type, _, field = text_.rpartition(" ")
            path = path[:level - 1] + [field]
            d = types.describe(c_type, 1)
            bit, last = ln.group(2), ln.group(3)   # "4:-" is a zero-width bit-field: bit and last are empty
            fields.append({"name": ".".join(p for p in path if p), "depth": level, "c_type": c_type, "kind": d["kind"],
                           "offset_bits": 8 * int(ln.group(1)) + (int(bit) if bit else 0),
                           "bits": (int(last) - int(bit) + 1) if bit and last else 0 if bit is not None else d["bits"],
                           "signed": d["signed"], "bit_field": bit is not None})
        row = {"row": "struct", "name": name, "size_bits": 8 * int(size.group(1)), "align_bits": 8 * int(size.group(2)), "fields": fields}
        if out.setdefault(name, row) != row:
            unlike.add(name)
    for name in unlike:   # two functions may each declare a struct of one name: clang's name does not say which is meant, so neither is stated
        del out[name]
    return out


def place_name(name):
    """A struct or union with no tag, named by where it is written: its kind, the file's base name, line and column.
    clang spells such a name differently by version and by where it is printed (`struct (unnamed at f.c:3:2)`,
    `struct cell::(unnamed at ./f.c:3:2)`, `(unnamed struct at ...)`); the place is what every spelling gives."""
    m = re.match(r"^(struct|union) (?:\w+::)*\((?:unnamed|anonymous)(?: struct| union)? at (.+):(\d+):(\d+)\)$", name)
    return f"{m.group(1)} (unnamed at {os.path.basename(m.group(2).replace(chr(92), '/'))}:{m.group(3)}:{m.group(4)})" if m else name


class ByPlace(dict):
    """Record layouts, looked up by place_name: an unnamed record is found however its name is spelled."""

    def __contains__(self, name):
        return dict.__contains__(self, place_name(name))

    def __getitem__(self, name):
        return dict.__getitem__(self, place_name(name))

    def get(self, name, default=None):
        return dict.get(self, place_name(name), default)


def probe_name(node):
    """The name a complete struct or union is asked for by at file scope: its tag, or None."""
    if node.get("kind") == "RecordDecl" and node.get("name") and node.get("completeDefinition"):
        return f"{node.get('tagUsed', 'struct')} {node['name']}"
    return None


def record_layouts(compiler, flags, source, cwd, names, types, unnamed, tagged):
    """clang's layout of each record names gives, laid out after the whole unit is read.
    -fdump-record-layouts-complete lays a record out where its definition closes, before an attribute
    written after the closing brace applies: a struct declared `{ ... } __attribute__((packed))`, as the
    kernel writes them, is printed unpacked, and sizeof in the same unit is then wrong too (clang 22.1.8,
    measured; tests/c/packed.c). Here the unit is included whole and each record is then asked for its
    size, which lays it out as written."""
    # a record's name may also be a macro's, which would be written out in its place
    tail = "".join(f"#undef {n.split()[-1]}\ntypedef char uorc_layout_{i}[sizeof({n})];\n" for i, n in enumerate(sorted(names)))
    text = '#include "' + str(source).replace("\\", "/") + '"\n' + tail
    dump = run(compiler, flags + ["-w", "-fsyntax-only", "-Xclang", "-fdump-record-layouts", "-x", "c", "-"], cwd, stdin=text.encode())
    return ByPlace(layouts(dump, types, unnamed, tagged))


def table(compiler, flags, source, cwd=None, with_layouts=False, declared=False):
    """The rows of one translation unit. With declared, bodies are skipped: faster, every declared function is listed and "defined" is null."""
    cwd = cwd or os.getcwd()
    model = data_model(compiler, flags, cwd)
    types, places, functions, unnamed, records, names, tagged, tags = Types(model), Places(), {}, {}, {}, set(), {}, {}
    args = flags + ["-w", "-fsyntax-only"] + (["-Xclang", "-skip-function-bodies"] if declared else []) + ["-Xclang", "-ast-dump=json", source]
    for node, raw in top_level(compiler, args, cwd):
        places.see(node, raw)
        kind = node.get("kind")
        if kind == "TypedefDecl":
            t = node["type"]
            under = t.get("desugaredQualType") or t["qualType"]
            types.typedefs[node["name"]] = t["qualType"] if under == node["name"] else under
            owned = next((c.get("ownedTagDecl", {}).get("id") for c in node.get("inner", []) if c.get("ownedTagDecl")), None)
            if owned in records:
                unnamed[records[owned]] = node["name"]
                names.add(node["name"])
                tagged[node["name"]] = f"{tags[owned]} {node['name']}"
        elif kind == "RecordDecl" and not node.get("name") and node.get("_file"):
            records[node["id"]] = (os.path.basename(node["_file"]), node["_line"], node["_col"])
            tags[node["id"]] = node.get("tagUsed", "struct")
        elif probe_name(node):
            names.add(probe_name(node))
        elif kind == "FunctionDecl" and not node.get("isImplicit"):
            body = any(c.get("kind") == "CompoundStmt" for c in node.get("inner", []))
            if not body and not declared:
                continue
            file = relative(node["_file"], cwd)
            row = {"row": "function", "name": node["name"], "file": file, "unit": relative(source, cwd), "line": node["_line"],
                   "in_main_file": file == relative(source, cwd), "defined": None if declared else True,
                   "static": node.get("storageClass") == "static", "inline": bool(node.get("inline")), "variadic": bool(node.get("variadic")),
                   "function_type": node["type"]["qualType"],
                   "params": [(p.get("name", ""), p["type"]) for p in node.get("inner", []) if p.get("kind") == "ParmVarDecl"]}
            key = (row["name"], row["file"] if row["static"] else "")
            if key not in functions or body:
                functions[key] = row
    used = set()
    for row in functions.values():
        row["result"] = types.result(row.pop("function_type"))
        row["params"] = [{"name": name, **types.describe(t["qualType"])} for name, t in row["params"]]
        for t in [row["result"]] + row["params"]:
            mentioned(t, used)
    rows = [{"row": "unit", "source": relative(source, cwd), "data_model": model, "functions": len(functions), "bodies": "skipped" if declared else "read"}]
    rows += sorted(functions.values(), key=lambda r: (r["file"] or "", r["line"] or 0, r["name"]))
    if with_layouts:
        found = record_layouts(compiler, flags, source, cwd, names, types, unnamed, tagged)
        rows += [found[name] for name in sorted(used) if name in found]
        for row in functions.values():
            for t in [row["result"]] + row["params"]:
                for d in (t, t.get("pointee") or {}):
                    if d.get("kind") in ("struct", "union") and d["canonical"] in found:
                        d["bits"] = found[d["canonical"]]["size_bits"]
        rows[0]["structs_without_layout"] = sorted(n for n in used if n not in found)
    return rows


def relative(path, root):
    """A file as clang names it, as a path from the root with forward slashes."""
    import posixpath
    if path is None:
        return None
    path, root = posixpath.normpath(path.replace("\\", "/")), posixpath.normpath((root or "").replace("\\", "/"))
    if root and path.startswith(root + "/"):
        path = path[len(root) + 1:]
    return path


def render(rows):
    return "".join(json.dumps(r, sort_keys=True, separators=(",", ":")) + "\n" for r in rows).encode("utf-8")


def unit_rows(cmd, source, extra, root, with_layouts, declared):
    compiler, flags, source = read_command(cmd) if cmd else ("clang", list(DIALECT), source.replace("\\", "/"))
    try:
        return source, table(compiler, flags + extra, source, root, with_layouts, declared)
    except Refused as r:
        if declared and "skip-function-bodies" in str(r):
            raise Refused("this clang has no -skip-function-bodies, so --declared cannot run; leave it out")
        raise
    except Exception as e:   # a defect of this tool: say where, and nothing of the unit's text
        import traceback
        at = traceback.extract_tb(e.__traceback__)[-1]
        raise Refused(f"internal: {type(e).__name__} at {os.path.basename(at.filename)}:{at.lineno} in {at.name}")


def main(argv, out):
    """signatures (--cmd FILE.cmd)... | --cmds LIST | FILE.c  [--root DIR] [--out DIR] [--layouts] [--declared] [-- CLANG_FLAGS...]"""
    import sys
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
        elif argv[i] in ("--layouts", "--declared"):
            opts[argv[i][2:]], i = True, i + 1
        else:
            rest.append(argv[i])
            i += 1
    if opts["cmds"]:
        cmds += [ln.strip() for ln in open(opts["cmds"], encoding="utf-8") if ln.strip()]
    if bool(cmds) == bool(rest) or len(rest) > 1 or any(r.startswith("--") for r in rest) or (len(cmds) > 1 and not opts["out"]):
        return 64
    layouts_, declared = bool(opts.get("layouts")), bool(opts.get("declared"))
    if not opts["out"]:
        try:
            out.write(render(unit_rows(cmds[0] if cmds else None, rest[0] if rest else None, extra, opts["root"], layouts_, declared)[1]))
        except Refused as r:
            print(f"uorc signatures: {r}", file=sys.stderr)
            return 1
        return 0
    # Many units: one file per unit under --out, named by its source, and a summary row per unit.
    folder, summary, failed = __import__("pathlib").Path(opts["out"]), [], 0
    for cmd in cmds or [None]:
        try:
            source, rows = unit_rows(cmd, rest[0] if rest else None, extra, opts["root"], layouts_, declared)
            target = folder / (source + ".sig.jsonl")
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(render(rows))
            summary.append({"row": "summary", "cmd": cmd, "source": source, "ok": True, "functions": rows[0]["functions"],
                            "structs": sum(r["row"] == "struct" for r in rows), "table": (source + ".sig.jsonl")})
        except (Refused, OSError) as r:
            failed += 1
            summary.append({"row": "summary", "cmd": cmd, "source": None, "ok": False, "error": str(r)[:200]})
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "summary.jsonl").write_bytes(render(summary))
    print(f"uorc signatures: {len(summary) - failed} of {len(summary)} units written to {folder}", file=sys.stderr)
    return 1 if failed else 0
