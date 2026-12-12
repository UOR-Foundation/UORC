# UORC

Understand what your C code does, and what has actually been checked.

UORC is to C what [UORust](https://github.com/UOR-Foundation/UORust) is to Rust
and [UOPython](https://github.com/UOR-Foundation/UOPython) is to Python. It
reads a C project and turns it into a source-linked
[Prism](https://github.com/UOR-Foundation/template) model. Its contract is
**route, admit or refuse**, never guess:

- A fact with a supported, unambiguous route becomes a model record.
- A function the lift can read becomes a LexLean definition, and Lean's kernel
  checks it against the answers the compiled original gave.
- Everything else is recorded, with the construct that stopped it, in
  `frontier.toml`, the work queue.

> **Important limit:** UORC does not prove C programs correct. A lifted function
> is held to the original, compiled by clang, on sampled inputs, boundaries
> first. That is differential evidence that Lean's kernel checks, not a proof
> for every input.

## Try it

```sh
python -m pip install -e .            # Python 3.11 or later; no dependencies
uorc lift path/to/project out          # writes out/Lifted.lex.tex and out/frontier.toml
printf 'function-body' | uorc route    # answers as the model does
npx prism-code check                  # Lean's kernel proves every theorem of app/
npx prism-code build                  # writes app/.prism/build/uorc.holo and replays its vectors
```

The lift needs `clang` on the path (`UORC_CLANG` names another). On Windows it
runs clang inside WSL. `check` and `build` need neither.

## What it reads, and why the source

UORC reads **clang's AST of the C source** (`-ast-dump=json`), not LLVM IR. In
that AST every conversion C makes silently, the integer promotions and the usual
arithmetic conversions, is already an explicit node carrying its type. So the
lift reads C's conversion rules from the compiler that implements them and never
re-derives them. The source also keeps what IR has lost: signedness, parameter
and type names, struct fields by name, macros' intent, and functions before the
optimiser inlined them away.

The dialect and the data model are declared, never assumed: GNU C11 with
`-fwrapv` and `-fno-strict-aliasing` for `x86_64-linux-gnu` (LP64, `char`
signed), the way the Linux kernel is built. The driver that answers the vectors
asserts that data model at compile time.

## What it contains

| Part | Path | What it is |
| --- | --- | --- |
| Route table | `model/routes.toml` | 30 kinds of C fact, each to one Prism record and facet, plus the vectors. The one source both sides read. |
| Route model | `app/src/Routes.lex.tex` | The table as UORC's own Prism app, written by `uorc model`. Its theorems prove the table total and every pair of routes refused as ambiguous. |
| Python router | `src/uorc/routes.py` | The same router in Python. `tests/test_routes.py` holds it to the model byte for byte. |
| Lift | `src/uorc/lift.py` | clang's AST to LexLean: integers of 8 to 64 bits, locals, `if`/`else`, calls of lifted functions. |
| Runtime model | `app/src/CInt.lex.tex` | A C integer of N bits as its two's complement pattern, a Nat below 2^N: wrapping arithmetic, signed order, truncating division, arithmetic right shift, sign extension, bitwise operators (`UC-10`). |
| Register | `frontier.toml` | Every function by the BLAKE3 kappa of its question: lifted, residue, foreign or effect, with ranked constructs. |
| First lift | `fixtures/`, `app/src/Lifted.lex.tex` | Plain C written for this repository, and its lift (`UC-09`). `tests/test_lift.py` holds the committed model and register to a fresh generation byte for byte. |

## The lift

Each function is routed to exactly one table:

| Table | Meaning |
| --- | --- |
| lifted | Translated and checked. Each answer of the compiled original becomes a theorem Lean's kernel proves by `decide`. |
| residue | Inside the language, but a construct the lift does not read yet (a loop, a `switch`, a struct value, a float). |
| foreign | Machine code or a function with no C body in the translation unit: inline assembly, a library call. |
| effect | Touches what is outside its own values: memory through a pointer, a global, a volatile object. |

The lift reads functions whose parameters and result are integers of at most 64
bits (`_Bool`, `char` to `long long`, and typedefs of them). Bodies may declare
and assign locals, use `+=` and its kin, `++` and `--` as statements, `if`/`else`
and `return`, over `+ - *`, unary `- ~ !`, comparisons, `&& || ?:`, `& | ^`,
casts, and calls of other lifted functions of the same file.

It refuses what C leaves undefined instead of choosing a meaning: `/` and `%`
unless the divisor is a literal that is not zero (and not minus one when
signed), shifts unless the count is a literal below the width, and a read of a
local before it is set.

Measured, not claimed, on the C under `fixtures/` with clang 21.1.8:

- 17 of 27 functions lifted, 204 vectors (12 a function: equal values, every order of distinct values, then each type's ends).
- 10 refused, one per cause: a `for` loop, a `switch`, a struct value, a
  `double`, division by a variable, a shift by a variable, a call of a refused
  function, a call with no body, a global, a pointer.

## The signature table

A lift from compiled code sees positional parameters of some width and no
signedness. The source says more. `uorc signatures` lifts nothing: it asks clang,
under a file's own compile command, and writes one JSON row per function, to be
joined by function name.

```sh
uorc signatures --cmd path/.name.o.cmd --root BUILD_ROOT --layouts > name.sig.jsonl
uorc signatures file.c --layouts -- -Iinclude -DNAME=1 > file.sig.jsonl
```

- `--cmd` reads a kbuild `.name.o.cmd` file (or any file holding one compile
  command), keeps every flag, drops `-c`, `-o` and the dependency-file flags,
  and runs that compiler from `--root`.
- The first row is the unit: the source and the data model (widths of `short`,
  `int`, `long`, pointers, the sign of `char`), read from that compiler under
  those flags.
- Each function row has its name, file, line, whether it is static, inline or
  variadic, and for its result and each parameter: the C type as written, the
  type with typedefs resolved, its kind, width and signedness, and what a
  pointer points to and whether through `const`.
- With `--layouts`, each struct or union a signature mentions gets a row with
  its size and every field's offset and width in bits, nested members included.
- Files are paths from `--root` with forward slashes. A function defined in a
  header keeps the header in `file` and names the `.c` file that pulled it in
  as `unit`. Statics repeat across files, so join on name and file.
- Many units in one call: repeat `--cmd`, or give `--cmds LIST` (one path a
  line), with `--out DIR`. Each unit gets `DIR/<source>.sig.jsonl`, and
  `DIR/summary.jsonl` has one row per unit, refused ones included.
- `--declared` skips function bodies: faster, lists every declared function,
  and writes `"defined": null` because it can no longer tell.

What clang's AST does not state is written as `null`, never guessed: an enum's
width, for one. Measured on the C under `tests/c` only (`UC-11`, level `open`);
it has not been run on a large project.

## What it does not do yet

Pointers and memory, structs, loops, `switch`, enums, floats, and anything a
kernel build needs to even parse a file (its include paths and `CONFIG_`
macros, which come from the build's compile commands). The register ranks
these by how many functions each stops.

## Licence

MIT OR Apache-2.0.

## The refusal register

`uorc lift` says whether a function is lifted. A large project asks an earlier question: which
construct, built next, frees the most functions? `uorc register` answers by measurement.

```
python -m uorc register --cmds LIST --root BUILD_ROOT --out DIR
python -m uorc queue DIR...
```

For every function a file defines, under that file's own compile command, it lists every cause
that stops the lift, not only the first. The queue then gives two counts per cause and per family
of causes: the functions it touches, and the functions it alone stops. The second is the work order.

- A row holds a name, a place, a key and causes. No text of the source is kept.
- A direct call is a boundary, as it is for the lifter of compiled code, so a function is charged
  with its own causes and not its callees'.
- `translated` means the translator admitted the body. Nothing was compiled, run or checked.
- Functions that headers define are skipped unless `--headers` is given; the unit row counts them.
- `queue` merges the per-file rows of runs made in shards, counting a function once.

It is measured on the C in this repository only (`UC-12`, level open).

## The memory emitter

The lift above has no memory, and the register shows memory is what stops nearly every function of a
large project. `uorc modelled` writes a C function over the model of memory the lifter of compiled
code already uses (hologram-compute, `vv/kernel/modelled-lift/prelude.lex`), so both lanes share one.

```
python -m uorc modelled FILE.c
UORC_MODELLED=FOLDER python -m uorc agree FILE.c
```

- A value is a UInt64 holding its bits; a pointer is an address; memory is one map from address to byte.
- A struct member is read and written at the offset and width clang states for it.
- What C leaves undefined is no claim, never a guess: a byte the map does not hold, a zero divisor,
  a shift by the width or more.
- It reads integers, pointers, members, subscripts, enums with a name, `if`, and void results. It
  refuses loops, switch, globals, bit-fields, struct values and locals whose address is taken.
- A direct call is a boundary, answered by the imports map (`kImport`, keyed as the other lane keys it):
  the callee's own lift, or a recorded answer. A call inside a condition is refused, since the memory
  after it would depend on the branch taken.

`agree` compiles the original with clang, runs it on arenas of known bytes, and compares the model's
result and every arena byte, call by call: agree, differ, or no claim. The model is run by the small
evaluator kept beside that prelude, which is not LexLean and proves nothing. Neither file is copied
into this repository; `UORC_MODELLED` names the folder holding them, and without it the agreement
tests are skipped.

`modelled --records FILE` and `agree --calls DIR` also write what the other lane's own tools read: a record per
function for its `workspace.py`, and each sampled call as a line for its compiled driver, so the same
calls can be judged by compiled Lean and not only by the evaluator.

For calls, `agree` renames each call site in the emitted functions to a recorder, which prints the
callee's arguments, the bytes it wrote into the arenas and its result; the model's imports are answered
from those records, as the other lane's driver answers them.

On `tests/c/memory.c`: 14 of 14 functions emitted; 325 calls agree, 0 differ, 11 no claim. On `tests/c/calls.c`: 6 of 6 emitted, 144 calls agree, 0 differ; swapped arguments, a stale
memory after a call and a trapped callee taken as returning are each seen as differ. This is
not yet a row of the register of claims in `model/ids.toml`, and no emitted text has been through
`lexlean check`.
