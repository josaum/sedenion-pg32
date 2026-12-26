# Verification record

The [checked source tree](https://github.com/josaum/sedenion-pg32/tree/a73f7f7c7ff7dce6ec17f766b9e6991f68976150/lean/tower) includes all nine public statements. The records below cover the same Lean inputs. UTC timestamps on the GitHub runner roll over to 26 December 2026 during the evening of 25 December in São Paulo.

| Artifact | Scope |
|---|---|
| [Comparator.log](Comparator.log) | First part of a clean local `bash scripts/check.sh` run. Includes both export lists, diagnostic messages and the Lean kernel verdict. |
| [lean-4.34.1.log](lean-4.34.1.log) | Remaining local output, with a fresh compile, all 931 individual axiom reports, the 640-theorem inventory and the converse rejection test. |
| [github.log](github.log) | Selected lines from the [Linux CI job](https://github.com/josaum/sedenion-pg32/actions/runs/51880955819/job/160399932918) with tool versions, kernel, isolation and test outcomes. |
| [crosscheck.json](crosscheck.json) | Standard signed-integer multiplication and the 168 lifted actions. Exhaustive mask tests in dimensions 8 and 16 reserve bit zero. At 16, 32,768 masks have that bit set. Of the remaining masks, one is empty, 32,244 fail the pair test and 523 pass. The larger rows use recursively generated supports. |
| [iq.json](iq.json) | Deterministic integer controls for band witnesses, response recombination, complex multiplication, phase, cancellation and distance scaling, including a synthetic 4,096-tap case. |

The input archives and build steps are pinned in [install-linux.sh](../scripts/install-linux.sh). Re-run the checks using the [instructions](../README.md). Timing, path and diagnostic lines can vary.

Comparator ran with its Lean kernel replay and an empty axiom list. Nanoda was disabled. Landrun reported no Landlock at all in the local environment. The GitHub runner reported ABI 8 with incomplete network restrictions for newer ABIs. Use a suitably isolated environment before checking untrusted submissions. The logs document the mathematical checks and these containment limits. There is no independent second-kernel attestation, hardware experiment or human peer review.
