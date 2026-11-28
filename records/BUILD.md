# Build record

What was built, where, and what failed. Two trees: the run's final commit `1392cbf` (never built whole before), and this branch at `3f8387f` (the attic move and the edited `cubical/Resident.agda`; later commits change no `.sml` or `.agda` file). Toolchain: HOL4 `a9846ebe`, CakeML `ed31510b`, Poly/ML 5.9.2, Agda 2.8.0 (official static binary), cubical v0.9. Nothing was built on a laptop. Raw results are beside this file.

## Agda (a 32-core, 122 GB build box; one process per module)

| Tree | Modules | Pass | Fail |
|---|---|---|---|
| `1392cbf`, `cubical/` | 928 | 923 | 5 |
| branch, `cubical/` | 330 | 330 | 0 |
| branch, `attic/cubical/` | 667 | 662 | 5 (the same 5) |

- Two modules fail on their own. `GenerativeAnnotatedArchive.agda:65` refers to a name that is not in scope (`Trace.C.warrant`). `GenerativeRequestArchiveAlignment.agda:41` has a type error (two terms that are not equal). Three more fail because they import one of those. All five were written in the last hours of the run and are now in the attic.
- `make cubical` (`cubical/check.sh`) fails at `1392cbf`: it stops at the first of those errors in batch 34 of 116 and never reaches the root. On the branch it passes, on a warm tree.
- `PurePresentation.agda` needs 52.0 GB of resident memory (GHC maximum residency 32.8 GB), not the "about 31 GB" the old METATHEORY.md stated. It was killed twice under 40 GB and 56 GB limits with no heap option, and passed in 11 minutes under a 56 GB limit with `+RTS -M50G`. `check.sh` sets no heap option, so a cold `make cubical` on a machine with less than about 60 GB free is expected to die. A cold run of `check.sh` on the branch was not made.
- With that module's interface cached, `Resident.agda` checks in 18 minutes and 5 GB.

## HOL4 and CakeML (a 24-thread, 123 GB build box shared with other work; `Holmake -k`)

| Tree | Theories | Built | Failed |
|---|---|---|---|
| `1392cbf`, `hol/` | 655 | 655 | 0 |
| `1392cbf`, `cake/` | 247 | 245 at the Makefile's 5120 MiB heap; 246 with a 12 GB heap | 1 |
| branch, `hol/` and `cake/` | 613 | 613 | 0 |
| branch, `attic/hol/` and `attic/cake/` | 365 | 364 | 1 (the same one) |

- `presentationWire` fails: the tactic proof of `pw_converted_check` does not go through. The theorem was committed unproved. It is in the attic.
- `framedExperimentChartExecution` runs out of Poly/ML heap at the 5120 MiB the Makefile sets and builds with 12000. It is a live theory (a root in `ROOTS`). On the branch it was not rebuilt at 5120, so `make translation` as written is expected to fail on it.
- The branch build reused the objects of unchanged theories. Whether a live theory depends on an attic theory was checked from the dependency lists inside the built objects: none does.
- Export checks, which regenerate each worker's compiler input from the proved declarations and compare it with the checked-in file: 12 of 12 pass at `1392cbf` and 13 of 13 on the branch (`kernel.sexp` is 411,855 bytes and matches).
- Not run: `make differential`, `make check-assembly` (needs the v3400 compiler release), `make test`, Candle.
- The `hol/` build at `1392cbf` took 8 minutes at `-j6`; `cake/` took 26 minutes at `-j4`.

## Examples under mutation (the Agda box)

`records/mutation/accept-mutation-bb2.log`. 93 examples: 20 change when a refusal is replaced by acceptance, 34 never see a refusal, 1 calls no worker, 38 could not run there (33 need a Candle binary, 3 need Agda on the path, 2 need arguments).

## What this says about "make metatheory passed"

At the final commit the Agda gate failed and the CakeML gate failed. The supervisor's last report of a full pass was eleven hours and about 1,900 commits earlier.
