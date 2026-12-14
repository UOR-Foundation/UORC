# Hand-written code in UORC, as debt

The owner's rule for Hologram: all code is generated from a LexLean model, never written by hand.
UORC's output already is LexLean. Its own engine is 4,114 lines and 1,411 branches of hand-written
Python under `src/uorc/`. This is its ledger, in the form of the generated-only plan: each file
with its lines and branches (where it still decides something a model should), and `needs`, the
LexLean capabilities that would let it be generated, by the names in the plan's closed list
(hub/model/hosts.toml). The total may only fall. Measured 2026-12-13 at the commit that adds prove.py.

| File | Lines | Branches | What it does | needs |
| --- | --- | --- | --- | --- |
| `modelled.py` | 1,202 | 497 | The memory emitter: clang's AST to LexLean text | text-parsing (clang's JSON) |
| `lift.py` | 596 | 234 | The integer lift over CInt | text-parsing, io-process |
| `agree.py` | 498 | 176 | Compiles the original, runs it on samples, compares with the model | io-process, io-files |
| `signatures.py` | 409 | 155 | Reads clang's AST and record layouts into types and widths | text-parsing, io-process |
| `routes.py` | 366 | 25 | Answers a route request from the table | none: the table is already a proved model (`app/src/Routes.lex.tex`); only its Rust projection is missing |
| `census.py` | 332 | 142 | The refusal register and its ranked queue | text-parsing, io-process |
| `prove.py` | 260 | 68 | States agreeing calls as theorems; runs the verifier and keeps verdicts | text-parsing (the verifier's diagnostics), io-process, io-files |
| `project.py` | 161 | 35 | A whole folder as one project and frontier | io-files |
| `__main__.py` | 173 | 48 | Command line | io-files |
| `blake3.py` | 64 | 17 | BLAKE3 for kappas | crypto-hash |
| `register.py` | 51 | 14 | Writes the integer lift's frontier.toml | io-files |

`io-process` (running another program and reading what it prints) is in the closed list now. UORC
runs clang (to read C) and the compiled original (to compare answers). Running clang could instead
become clang's output handed in as input, which turns it into text-parsing; running the compiled
original cannot.

The first payment is `routes.py`: export `PrismUorc.App.dispatch` with `lexlean production` to
`rust-std`, check it byte-equal in CI, and delete the Python. Not yet run: the export verifies the
project with Lean first, and this machine had 4.5 GB of free memory, under the 6 GB floor for a
heavy build.
