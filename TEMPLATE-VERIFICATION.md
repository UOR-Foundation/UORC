# Template repository verification

This repository instantiates the universal verification policy in
`VERIFICATION.md` for the template itself, which is a Prism application: the
starter app in `app/`, which every new app begins as. One command is its whole
gate:

| Command | Enforces | IDs |
| --- | --- | --- |
| `prism-code check` | LexLean checks the model; Lean's kernel proves its theorem within its declared axioms (R4); R1 to R3 and R5 over `model/`, `features/suites/` and `CONFORMANCE.md`; `template.lock` over the universal policy; LexLean's lock check (R6) | `APP-01` |
| `prism-code build` | `CONFORMANCE.md` from the register, then `check`, then the holo, with its acceptance vector replayed | `APP-01` |

The register holds `APP-01`, so every check runs over a real row, scenario and
theorem.

## Planted defects

Each was applied to a copy of this repository and run with `prism-code check`,
which exited 1 and named the code below. Restored, the same command exits 0
with no violation.

| Rule | Planted defect | Refused with |
| --- | --- | --- |
| R1 | a line added to `CONFORMANCE.md` by hand | `contract.conformance` |
| R2 | `APP-01` given the level `built` | `contract.level` |
| R3 | `APP-01` names `App.answers_with_a_request`, which the model does not state | `contract.theorem-unstated` |
| R3 | `APP-01` with no `theorems` | `contract.untested` |
| R3 | `dispatch` answers `0x`, so `answers_with_the_request` is false | `contract.theorem-unproved` |
| R3 | `APP-01`'s scenario tagged `@APP-09`, which is not registered | `contract.unregistered` |
| R5 | `APP-01` given the failure `refused`, with no `@rejects` scenario and no vector refused with it | `contract.rejects-scenario`, `contract.refusal-unreplayed` |
| policy | a line added to `AGENTS.md` | `contract.policy-drift` |
| contract | the register's spec is `template/3` | `contract.spec` |

## UORC's own planted defects

Each was applied in place, run with `prism-code check`, and restored; restored,
`check` exits 0 with 226 of 226 theorems proved.

| Rule | Planted defect | Refused with |
| --- | --- | --- |
| R3 | the lifted `clamp` (`fixtures/arith.c`) compares with the unsigned `<?` in place of `CInt::slt`, so it ignores the sign of an `int` | `proof.rejected` and `contract.theorem-unproved` for `UC-09` on 3 of 12 vectors (`Lifted.v_c_arith_c_clamp_8`, `_9`, `_12`), the three whose inputs straddle the sign bit |
| | `app/src/Lifted.lex.tex` or `frontier.toml` edited by hand | `tests/test_lift.py` (`test_model_is_the_generation_of_the_fixtures`, `test_register_is_the_generation_of_the_fixtures`) |
| | `app/src/Routes.lex.tex` edited by hand | `tests/test_routes.py` (`test_model_is_the_generation_of_the_register`) |

The first row is evidence on 12 sampled inputs per function, not a proof for
every input: the nine vectors that keep all three values on one side of the
sign bit still pass with the defect in place.

## Repository baseline planted-defect qualification

The new repository baseline workflow is a structural hygiene check only, not model
qualification or effective governance admission. The exact workflow blob
`2830469d10f9f5af1c36e487cb4fa2282903c5b2` was retrieved, Git-hash checked,
and its unchanged Bash `run` block extracted in an isolated local Git fixture.
The tested command was `EVENT=pull_request PR_BASE=<base> HEAD_SHA=<head> bash guard.sh`,
with real committed fixture revisions; every plant was restored before the next.

| Fixture | Actual exit | Diagnostic |
| --- | ---: | --- |
| Valid committed documents and change | 0 | Accepted |
| Empty README | 1 | Empty committed document: README.md |
| Whitespace-only README | 1 | Blank committed document: README.md |
| NUL in README | 1 | NUL byte in committed document: README.md |
| Invalid UTF-8 in README | 1 | Invalid UTF-8 document: README.md |
| Trailing whitespace in changed README | 2 | README.md:1: trailing whitespace. |
| README replaced by a symlink | 1 | Missing or invalid committed document: README.md |
| README removed | 1 | Missing or invalid committed document: README.md |
| Incorrect expected HEAD | 1 | Exact revision comparison refused |
| Restored valid revision | 0 | Accepted |

All ten expected outcomes observed. These are local fixture results for the
identical committed workflow bytes, not a claim that the provider rejected a
real merge, that this guard proves the product, or that repository-specific
owner authority has been established. The pinned SDK and native test gate
remain separate and mandatory.
