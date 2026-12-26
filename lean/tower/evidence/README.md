# Verification record

The [checked source tree](https://github.com/josaum/sedenion-pg32/tree/c70a176c2bb1693df5c00e3448ad7b4dc3767e9b/lean/tower) includes all fourteen public statements. The records below cover the same Lean inputs. UTC timestamps on the GitHub runner roll over to 26 December 2026 during the evening of 25 December in São Paulo.

| Artifact | Scope |
|---|---|
| [Comparator.log](Comparator.log) | First part of a clean local `bash scripts/check.sh` run. Includes the four export lists, diagnostic messages and both Lean kernel verdicts. |
| [lean-4.34.1.log](lean-4.34.1.log) | Remaining local output, with a fresh compile, all 1,056 individual axiom reports, the 716-theorem inventory and both converse rejection tests. |
| [github.log](github.log) | Selected lines from the [Linux CI job](https://github.com/josaum/sedenion-pg32/actions/runs/51885593888/job/160414910370) with tool versions, kernel, isolation and test outcomes. |
| [crosscheck.json](crosscheck.json) | Standard signed-integer multiplication and the 168 lifted actions. Exhaustive mask tests in dimensions 8 and 16 reserve bit zero. At 16, 32,768 masks have that bit set. Of the remaining masks, one is empty, 32,244 fail the pair test and 523 pass. The larger rows use recursively generated supports. |
| [iq.json](iq.json) | Deterministic integer controls for band witnesses, response recombination, complex multiplication, phase, cancellation and distance scaling, including a synthetic 4,096-tap case. |
| [adaptive.json](adaptive.json) | [Independent checks](../check_adaptive.py) of the Cartesian rule through dimension 256 and the induced cycles through 512. Subset dynamic programming covers all 128 and 32,768 imaginary demands in dimensions 8 and 16. In dimensions 32 and 64 the respective domains are the 7- and 14-axis examples only. Eight actual [Lean plans](../Examples.lean) are checked against these optima and direct integer I/Q measurements. |

The input archives and build steps are pinned in [install-linux.sh](../scripts/install-linux.sh). Re-run the checks using the [instructions](../README.md). Timing, path and diagnostic lines can vary.

Comparator ran with its Lean kernel replay and an empty axiom list. Nanoda was disabled. Landrun reported no Landlock at all in the local environment. The GitHub runner reported ABI 8 with incomplete network restrictions for newer ABIs. Use a suitably isolated environment before checking untrusted submissions. The logs document the mathematical checks and these containment limits. There is no independent second-kernel attestation, hardware experiment or human peer review.
