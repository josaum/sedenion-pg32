# Verification record

The [checked source tree](https://github.com/josaum/sedenion-pg32/tree/de34d376f922769d7669026719a5c814217fd05f/lean/tower) includes all 34 Comparator statements. The records below cover the same Lean inputs. The recording covers the tower, adaptive planning, the [ratio bounds](../docs/002.md) and [heptagon stability](../docs/003.md).

| Artifact | Scope |
|---|---|
| [Comparator.log](Comparator.log) | First part of a clean local `bash scripts/check.sh` run. Includes the eight export lists, diagnostic messages and four Lean kernel verdicts. |
| [lean-4.34.1.log](lean-4.34.1.log) | Remaining local output, with a fresh compile, all 1,414 individual axiom reports, the 970-theorem inventory and four converse rejection tests. |
| [github.log](github.log) | Selected lines from the [Linux CI job](https://github.com/josaum/sedenion-pg32/actions/runs/51897733756/job/160453724970) with tool versions, kernel, isolation and test outcomes. |
| [crosscheck.json](crosscheck.json) | Standard signed-integer multiplication and the 168 lifted actions. Exhaustive mask tests in dimensions 8 and 16 reserve bit zero. At 16, 32,768 masks have that bit set. Of the remaining masks, one is empty, 32,244 fail the pair test and 523 pass. The larger rows use recursively generated supports. |
| [iq.json](iq.json) | Deterministic integer controls for band witnesses, response recombination, complex multiplication, phase, cancellation and distance scaling, including a synthetic 4,096-tap case. |
| [adaptive.json](adaptive.json) | [Independent checks](../check_adaptive.py) of the Cartesian rule through dimension 256 and the induced cycles through 512. Subset dynamic programming covers all 128 and 32,768 imaginary demands in dimensions 8 and 16. In dimensions 32 and 64 the respective domains are the 7- and 14-axis examples only. Eight actual [Lean plans](../Examples.lean) are checked against these optima and direct integer I/Q measurements. |
| [slim.json](slim.json) | [Matching and independence recursion](../check_slim.py) on all 707,281 masks with nonzero low labels and at most two choices in each of four rows in 32D. The census includes the empty mask. It also verifies the 21 pairwise separation counts in the adaptive family of cuts. |

The input archives and build steps are pinned in [install-linux.sh](../scripts/install-linux.sh). Re-run the checks using the [instructions](../README.md). Timing, path and diagnostic lines can vary.

Comparator ran with its Lean kernel replay and an empty axiom list. Nanoda was disabled. Landrun reported no Landlock at all in the local environment. The GitHub runner reported ABI 8 with incomplete network restrictions for newer ABIs. Use a suitably isolated environment before checking untrusted submissions. The logs document the mathematical checks and these containment limits. There is no independent second-kernel attestation, hardware experiment or human peer review.
