# UORC: language lifting architecture

## Purpose and boundary

The existing [README](../../README.md) describes source-linked translation of supported C facts and functions into Prism/LexLean records. Route, admit or refuse; do not silently infer unsupported behavior. Sampled agreement against the clang-compiled original is differential evidence, not proof of correctness of all source programs or of the translator.

## Source ownership map

| Boundary | Existing source | Responsibility |
| --- | --- | --- |
| CLI | [__main__.py](../../src/uorc/__main__.py) | Entry and command routing |
| Fact routing | [route table](../../model/routes.toml), [router](../../src/uorc/routes.py) | Declared routes and refusals |
| Translation | [lifter](../../src/uorc/lift.py) | Source-to-LexLean translation and supported forms |
| Project closure and compiler evidence | [project](../../src/uorc/project.py), [signatures](../../src/uorc/signatures.py), [prove](../../src/uorc/prove.py), [agreement](../../src/uorc/agree.py) | Project inventory, typed call/signature mapping and sampled verification |
| Modelled memory path | [modelled](../../src/uorc/modelled.py), [generated-code debt](../generated-code-debt.md) | Model-backed memory behavior and documented open limitations |
| Evidence register | [register](../../src/uorc/register.py), [IDs](../../model/ids.toml), [ledger](../../model/ledger.toml) | Recorded dispositions, claims and evidence boundaries |
| Formal model | [app/src](../../app/src/) | CInt and Codes; bounded integer and conversion semantics; model definitions and checked vectors |
| Qualification | [tests](../../tests/), [scenarios](../../features/suites/), [verification](../../VERIFICATION.md) | Product-specific tests and existing Prism checks |

Python 3.11+ and clang for lifting; [pyproject.toml](../../pyproject.toml) declares the CLI and build dependencies. The documented dialect is GNU C11 on x86_64-linux-gnu.

## Change control

Preserve the actual product model, generated [CONFORMANCE.md](../../CONFORMANCE.md), exact dependency selection and existing acceptance gate. Keep observed source claims distinct from independently replayed evidence. This source map does not assert successful execution, universal correctness, accepted owner identity or production readiness. Record authenticated architectural decisions and exact-revision evidence through the existing issue/PR process.
