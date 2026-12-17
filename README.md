<picture>
  <source srcset="assets/readme-banner.webp" type="image/webp">
  <img src="assets/readme-banner.png" alt="UORC: C to LexLean, with the UOR Foundation prism emblem and spectrum.">
</picture>

# UORC

C code can hide behavior in implicit conversions and target-specific semantics. UORC records supported interpretations and refusals.

[Try it](#try-it) · [What it reads, and why the source](#what-it-reads-and-why-the-source) · [What it contains](#what-it-contains) · [The lift](#the-lift) · [The signature table](#the-signature-table) · [What it does not do yet](#what-it-does-not-do-yet) · [Licence](#licence) · [The refusal register](#the-refusal-register) · [A whole folder at once](#a-whole-folder-at-once) · [Calls as theorems: uorc prove](#calls-as-theorems-uorc-prove) · [The memory emitter](#the-memory-emitter)

[![License: MIT OR Apache-2.0](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-718096)](LICENSE-MIT) [![Verification scope](https://img.shields.io/badge/evidence-verification-718096)](VERIFICATION.md)

Understand what your C code does, and what has actually been checked.

UORC is to C what [UORust](https://github.com/UOR-Foundation/UORust) is to Rust
and [UOPython](https://github.com/UOR-Foundation/UOPython) is to Python. It
reads a C project and turns it into a source-linked
[Prism model](https://github.com/UOR-Foundation/prismpm). Its contract is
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

## Evaluate the route-only path

From a source checkout, using Python 3.11 or later and a POSIX shell:

```sh
printf 'function-body' | PYTHONPATH=src python -m uorc route
```

Expected first line: `route UC-R14`. Earlier source `39d358ed` passed 3/3 route parity tests on Python 3.12. The source at `f9681ee` was qualified with Clang 20.1.2, pinned modelled-lift inputs, LexLean 0.4.6 and prism-code 0.11.14: 92 native tests (no skips), 226 kernel theorems and 40 acceptance vectors passed. These results apply to that source and environment, not arbitrary C programs or newer toolchain versions.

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

## A whole folder at once

```sh
UORC_MODELLED=path/to/modelled-lift python -m uorc project SRC --out DIR
cd DIR && lexlean lock && lexlean check
python -m uorc project SRC --out DIR --check
```

As `uorust project` does for a Cargo workspace, this writes every C file under SRC as one LexLean
project over the shared model of memory: `src/Lifted.lex.tex` (the prelude, then each function the
memory emitter admits; file n is unit n), `frontier.toml` (each function lifted or refused with
its first cause, each file that did not compile with the default flags), and `records.json` for
the other lane. `--check` writes nothing and says whether DIR is the current projection. Lifted
means a definition was written and lexlean check reads it; whether its calls agree is `uorc agree`'s
question. On `tests/c`: 86 of 94 functions lifted, and lexlean check accepts the project.

## Calls as theorems: uorc prove

```
UORC_MODELLED=FOLDER python -m uorc prove FILE.c --out DIR [--per N] [--verify]
```

`agree` compares the model with the compiled original using the other lane's evaluator, which proves
nothing. `prove` states the first N agreeing calls of each function (4 by default; the first samples
are the boundary values) as LexLean theorems. Each says that the model, started on the arena bytes and
globals the original started on, returns the original's result and leaves the bytes the original left.
The proof is `reflexivity{}`: Lean's kernel evaluates both sides. `statements.json` lists each
function as stated (with each theorem's kappa over its definition and its statement) or not stated,
with the cause.

With `--verify`, `lexlean verify` decides them, in a loop modelled on `uorust prove`:
- An axiom set the verifier reports (LLV7005) is learned, and the run is repeated.
- A theorem a diagnostic points into is refused and taken out.
- A failure no diagnostic points at decides nothing.

`verdicts.json` gives each theorem as proved, refused or undecided. Proved is said only of a theorem
present in a run that exited 0.

A proved theorem is a fact about the model, checked by the kernel, for that one call. That the
original gave the same answer is still a run of the compiled original, not a proof. Functions whose
calls cross a boundary are not stated yet, since the imports map holds functions and cannot be written
as a literal. Functions that call through a pointer are not stated either.

On `tests/c/memory.c`, every one of the 14 functions is stated, and `lexlean check` accepts the
module. `lexlean verify` has not been run here: it needs Lean and about 6 GB of free memory.

## The memory emitter

The lift above has no memory, and the register shows memory is what stops nearly every function of a
large project. `uorc modelled` writes a C function over the model of memory the lifter of compiled
code already uses (Hologram-Technologies/holo-linux, `modelled-lift/prelude.lex`), so both lanes share one.

```
python -m uorc modelled FILE.c
UORC_MODELLED=FOLDER python -m uorc agree FILE.c
```

- A value is a UInt64 holding its bits; a pointer is an address; memory is one map from address to byte.
- A struct member is read and written at the offset and width clang states for it.
- What C leaves undefined is no claim, never a guess: a byte the map does not hold, a zero divisor,
  a shift by the width or more.
- It reads integers, pointers, members, subscripts, enums with a name, `if`, and void results. It
  refuses loops, switch, globals, bit-fields and structs copied whole.
- A local whose address is taken, a local array and a local struct live in a frame in memory, at
  addresses made up as the other lane makes them; a read before a write is no claim. An initializer
  list zero-fills the object, then stores its members.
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

`modelled --cmd` and `agree --cmd FILE.o.cmd --root DIR` read a kbuild unit under its own compile command, as `register`
does, and runs it natively as a user-space program: the same text under the same `-D`, `-I` and
`-include` flags, with the flags only a kernel can run or link (`-mcmodel=kernel`, `-ffreestanding`,
`-mno-red-zone`, `-pg`, `-mfentry`, return thunks, the stack protector's segment guard) left out. A
function the unit declares and some body names, and has no body for, gets a stand-in (below); an
extern variable some body names gets weak storage. A unit whose harness does not compile is refused
with clang's first error line. Nothing is written but the `--calls` folder and the counts. On
`tests/c/kunit` (a kernel-shaped unit written for the tests): 4 of 4 emitted, 96 calls agree, 0 differ.

A pointer argument leads to sample memory of the shape its type says: the object itself (at most 1,536
bytes of it, at least 64), and after it one object for each type its pointers lead to that the function
points at, at most 4,096 bytes together. Such a pointer is null in one call of eight. A chain of one type
ends after its second object, a list's head starts as an empty list, and bytes a string may be read from
hold a zero. Every other pointer keeps random bytes and leads nowhere. In one call of four most bytes of
the sample memory and of the globals are zero: any bytes hardly ever hold a small count, a false flag or an
empty list. `prove` states no call whose
sample memory is over 384 bytes.

`agree --part K/N` compares every Nth function of the file from the Kth on (K from 0) and prints only
those, so a file with many functions can be compared in N runs. The samples of a function depend on its
place among the calls of its run, so its counts in parts and in one run need not be equal.

For calls, `agree` renames each call site in the emitted functions to a recorder, which prints the
callee's arguments, the bytes it wrote into the arenas and its result; the model's imports are answered
from those records, as the other lane's driver answers them.
The recorders are put into the file's preprocessed text, where a call written by a macro has a place of
its own. A variadic callee gets one recorder for each list of argument types it is given. An argument that
is constant text is recorded by its bytes, the closing zero included.

A record keeps no write to a global. Where a model names globals, each recorder looks at them before and
after its callee. If the callee changed one, the call is made again with a stand-in for every callee, and a
stand-in writes nothing. The call's line then carries the word `watched`; without it the kernel lane's judge
makes no claim for a model that names globals and calls others.

On `tests/c/memory.c`: 14 of 14 functions emitted; 325 calls agree, 0 differ, 11 no claim. On `tests/c/calls.c`: 6 of 6 emitted, 144 calls agree, 0 differ (in 8 of them a stand-in answers for `report`, which is only declared); swapped arguments and a stale
memory after a call are each seen as differ. A function no unit here defines gets a stand-in. It
answers with a value chosen by its name and the call's number (an integer, 0 or 1 for a `_Bool`, a null
pointer), writes nothing but a local its caller never set, and the record says `stub`; the model is told the same answer. Such a call
tests the caller given that answer, not the callee, and `agree` counts these calls apart. A callee that
never returns, or whose result is not one value, still ends the call: no claim.
When a call ends the process other than by an illegal instruction, it is made once more with a
stand-in answering for every recorded callee: a callee that only a kernel can run says nothing about
its caller. A caller that crashes by itself stays no claim. A `_Bool` read from memory whose byte is neither 0 nor 1 gives the model no answer, so that call is no claim: the
samples keep such a byte to 0 or 1 only where the pointer's type says it is a `_Bool`, and C gives any other byte no meaning. A pointer read from the sample memory, or
from a global the model names, leads nowhere; one that is passed on is recorded by its value, and so is one
into such a global, whose address the model is given.
A call in which the original crashes is never compared. It is counted (`crashed`), and its line says where the
crash was: `fault:null`, `fault:wild` (random bytes taken for a pointer), `fault:denied` or `fault:unmapped`, with
the address. A unit whose own command lacks `-fno-delete-null-pointer-checks`, as a program that helps build
the kernel does, is compiled here with it, and the output says so: without it the compiler may drop a write
through a null pointer, which C leaves undefined, and the original returns where the model carries the write out.

In one call of four most sample bytes are zero, and there every pointer in a global a model names is null: a
list that is empty. A pointer argument the function moves back from (`argv--`) has 64 bytes of memory in
front, given in the call's line as `pre:ADDRESS:BEFORE:AFTER`. Constant text a caller chose among is recorded by
its bytes where the callee takes constant characters.

On `tests/c/frame.c`: 13 of 13 emitted, 273 calls agree, 0 differ, 39 no claim (reads before a write,
and an out-array the caller never wrote). A pointer a callee is given into the caller's frame is
recorded as the bytes behind it (`*HEX`), and what the callee leaves there as `aK+off=hex`; the
model's call is matched by those bytes at its own argument and given those writes, as the other
lane's driver does. The span runs from the pointer to the end of the local object the call site took
it from, so an array passed as a pointer and a byte pointer into a local are covered; where the call
site names no local, it is one object of the pointed-at type, and a byte or void pointer then claims
nothing. The stack is marked before the call, so a local the function never set is known by its marks
and recorded as `__`: a byte neither side set is the same question, and one that only one side set is no
claim. Where a stand-in is given such a place it leaves something there, shown in the record, as the
callee it stands for would. This is taken by aligned fours: a smaller local never set stays no claim.

A loop is its own definition, as the other lane writes one: it takes the memory and each local set
where the loop starts, matches on the fuel first (one unit a turn; out of fuel is no claim), and
runs what follows the loop on the way out. `break` and `continue` go there or round again. Loops
that call each other, as nested loops do, are one mutual group. On `tests/c/loops.c`: 10 of 10
emitted, 240 calls agree, 0 differ, 0 no claim; lexlean check accepts the text. A local never set
before a loop and read after it is refused.

A GNU statement expression `({ ...; value; })` runs its statements straight through in place;
one that holds a branch or a loop is refused. `__builtin_expect` is its first argument. A comma,
an assignment, a compound assignment and an increment may be used as values. A write on one side
of `&&`, `||` or `?:` is refused (cause "effect in a condition"): that side's model is evaluated
apart, and the write would be lost. On `tests/c/exprs.c`: 8 of 9 emitted, 192 calls agree, 0 differ.

A global is memory at an address its own parameter gives, `g_<name>` before `memory` (`_u<unit>`
added for a static one), as the other lane names it. Constant data the file states (a `const`
global with a value the lift works out, or a string literal) is stored before the body runs at an
address made up from 0x100000000000, 16-aligned, never the same twice. A record lists each global
under "globals". In the checker, each writable global is filled with seeded bytes before the call
and read back after; a returned address of placed data is compared by the text at it where the
function returns characters, and is no claim otherwise, since the original's address is elsewhere. On `tests/c/globals.c`: 7 of 7 emitted, 144 agree, 0 differ, 24 no claim.

A switch is a chain of tests on its value: each case runs from its label to the end of the body,
falling through, then what follows the switch; `break` goes there and `continue` to the loop around
it. GNU case ranges are read; a label inside a nested block is refused. A struct or union assigned
or initialized whole is copied 8, 4, 2 and 1 bytes at a time, every byte read before any is written.
A local that a path reaches without passing its declaration is refused, never read as a global. On
`tests/c/switch.c`: 6 of 6 emitted, 144 agree, 0 differ.

A call through a pointer is the other lane's `(kCall callbacks target a..f)`: the callbacks map
gives the stand-in for the target, taken to write nothing, and a target it does not hold is no
claim. The record says `indirect` and carries that note. This checker cannot yet give the model a
real callee, so it gives every such call no claim: these functions are emitted and pass lexlean
check, and nothing here says their calls agree. This is
not yet a row of the register of claims in `model/ids.toml`, and no emitted text has been through
`lexlean check`.
