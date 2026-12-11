<picture>
  <source srcset="assets/readme-banner.webp" type="image/webp">
  <img src="assets/readme-banner.png" alt="UORC: C to LexLean, with the UOR Foundation prism emblem and spectrum.">
</picture>

# UORC

C code can hide behavior in implicit conversions and target-specific semantics. UORC records supported interpretations and refusals.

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

[Try it](#try-it) · [What it reads, and why the source](#what-it-reads-and-why-the-source) · [What it contains](#what-it-contains) · [The lift](#the-lift) · [What it does not do yet](#what-it-does-not-do-yet) · [Licence](#licence)

[![License: MIT OR Apache-2.0](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-718096)](LICENSE-MIT) [![Verification scope](https://img.shields.io/badge/evidence-verification-718096)](VERIFICATION.md)

## Try it

From a source checkout, first exercise the route-only path (Python 3.11 or later, POSIX shell):

```sh
printf 'function-body' | PYTHONPATH=src python -m uorc route
```

Expected first line: `route UC-R14`. Observed on Python 3.12; all 3 route parity tests passed. Clang was unavailable, so compiled lift and kernel qualification remain NOT_RUN.

The following full workflow is source-checkout guidance, not a published-package or proof receipt:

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

## What it does not do yet

Pointers and memory, structs, loops, `switch`, enums, floats, and anything a
kernel build needs to even parse a file (its include paths and `CONFIG_`
macros, which come from the build's compile commands). The register ranks
these by how many functions each stops.

## Licence

MIT OR Apache-2.0.
