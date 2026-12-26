# Lean projects

Use the working directory of the project being checked. Each directory has its own toolchain.

| Project | Scope | Dependencies |
|---|---|---|
| [tower](tower/README.md) | Family 001, all stages, Cauchy reals, sparse orbits, optimal covers and real/IQ measurements | Lean 4.34.1 core. [Comparator](tower/ComparatorChallenges/README.md) and [source audit](tower/evidence/README.md) run separately from ordinary builds. |
| [pg32](pg32/) | Earlier finite geometry | Lean 4.15 series |
| [real](real/) | Earlier real-analytic project | Lean 4.15 series with Mathlib |

The [formalization catalogue](tower/formalization.yaml) and [statement map](tower/docs/001.md) describe the new project only. The older packages can still be built separately.
