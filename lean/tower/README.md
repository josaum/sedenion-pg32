# Free coordinate supports in the Cayley–Dickson tower

[Manuscript](../../preprints/Free-Supports-Cayley-Dickson/FreeSupports.pdf) · [Statement map](docs/001.md) · [Ratio note](docs/002.md) · [Stability theorem](docs/003.md) · [Exceptions and signs](docs/004.md) · [Machine-readable catalogue](formalization.yaml) · [Replay evidence](evidence/README.md)

This is a standalone Lean 4.34.1 project. Run Lake here. The two older Lean trees have their own toolchains and dependency policies.

The main objects are the standard real Cayley–Dickson product, nonempty sets of permitted imaginary axes and the action on their indices. A free support must allow arbitrary real coefficients and trivial kernels against the entire ambient algebra. The scalar coefficient is unrestricted. At dimension $D=8\cdot2^k$, the minimum size of a family of free supports covering all imaginary axes is $2^k$. The family may overlap. The joint energy theorem uses a partition.

The [quantitative extension](docs/002.md) proves $3\theta\le4\alpha$ for every demand through 64D. A uniform sublinear error in the same inequality would suffice to settle it at all stages. The unrestricted bound remains open from 128D.

The [stability theorem](docs/003.md) proves the sharp $4/3$ bound at every stage when each high-bit prefix carries at most two labels from $1,\ldots,7$ and no zero label. Equality holds precisely for disjoint unions of heptagons. Without such a cycle, $10\theta\le13\alpha$.

## Reproduce the full check

On Linux x86-64 use Bash, curl, GNU tar, zstd, Git, a C toolchain, GNU coreutils and Python 3.10 or later. No Python packages are needed. The installer downloads the official Lean archive and landrun, verifies both SHA-256 hashes, verifies the two Git source trees, then builds the checker. The install directory must be empty. Keep several GB of space free.

```sh
cd lean/tower
tools=$(mktemp -d)
bash scripts/install-linux.sh "$tools"
export PATH="$tools/lean/bin:$tools/bin:$PATH"
bash scripts/check.sh
```

The checker build uses [Comparator d03acab](https://github.com/leanprover/comparator/tree/d03acab154d269c06e60e4de7e4cc85deebff94b) and its [lean4export 076e8e5](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) dependency. These sources target the 4.34 release line. The installer redirects the checker dependency to the verified local archive. Lean 4.34.1 builds the tools and the proof project. The proof package itself has no external Lake dependencies.

With these tools on PATH, the individual checks run as follows.

```sh
lake env comparator ComparatorChallenges/Tower.json
lake env comparator ComparatorChallenges/Adaptive.json
lake env comparator ComparatorChallenges/Ratio.json
lake env comparator ComparatorChallenges/Slim.json
lake env comparator ComparatorChallenges/Wire.json
lake env comparator ComparatorChallenges/Probe.json
lake build SedenionPG32
python3 verify.py
python3 scripts/regression.py
lake env lean Examples.lean
```

- **Statement check.** Nine statements in [Tower.lean](ComparatorChallenges/Tower.lean) are checked against [Results.lean](SedenionPG32/Results.lean). Five more in [Adaptive.lean](ComparatorChallenges/Adaptive.lean) are checked against [AdaptiveResults.lean](SedenionPG32/AdaptiveResults.lean). Eleven additional statements in [Ratio.lean](ComparatorChallenges/Ratio.lean) are checked against [RatioResults.lean](SedenionPG32/RatioResults.lean). Ten on stability in [Slim.lean](ComparatorChallenges/Slim.lean) are checked against [SlimResults.lean](SedenionPG32/SlimResults.lean). Five in [Wire.lean](ComparatorChallenges/Wire.lean) correspond to [WireResults.lean](SedenionPG32/WireResults.lean) and two in [Probe.lean](ComparatorChallenges/Probe.lean) to [ProbeResults.lean](SedenionPG32/ProbeResults.lean). All six allowlists are empty. The reference proofs also have no placeholders. The lower definitions and lemmas are shared. Read the [trust boundary](ComparatorChallenges/README.md) before changing them.
- **Source audit.** [verify.py](verify.py) rebuilds 116 modules from source in a fresh temporary directory with a restricted import path. It matches [Audit.lean](Audit.lean) to the inventory and requires a clean `#print axioms` line for each of 1,477 named declarations, including 1,015 theorems. This count excludes generated auxiliaries, the import-only root and the separate reference copies. The inventory follows the project's top-level declaration style. It is a source scan, with transitive dependencies checked by Lean.
- **Controls.** The regression script rejects forbidden source constructs, regenerates the finite Fano witness table, checks the fixed integer results and compares eight Lean plans with independent dynamic programming. The two-label census checks all 707,281 masks in its 32D domain. Comparator must reject six valid proofs of reversed equivalences, one per challenge. All six diagnostics must match.
- **Scope.** No Mathlib, user axioms, `sorry`, `native_decide` or standard axiom dependencies appear in the audited library. The audit covers this project only. The core natural numbers and integers, Lean kernel, elaboration and build tools remain part of the computing environment.

## Run the exact planner

[Examples.lean](Examples.lean) prints the minimum class count followed by pairs of coordinate indices and labels. To inspect the first demand with a strict gap, use this snippet after building the library.

```lean
import SedenionPG32.AdaptiveResults
open SedenionPG32.CD SedenionPG32.CD.Adaptive

#eval
  let s := demand 0
  let p := plan 2 s
  (p.1, (tasks s).map (fun i => (index i, p.2 i)))
```

In dimension 32 the four classes are $\{1,17\}$, $\{2\}$, $\{10,26\}$ and $\{19,27\}$. Only three of these seven axes can be pairwise incompatible. Dropping 27 reduces the optimum to three. [AdaptiveResults.lean](SedenionPG32/AdaptiveResults.lean) proves that the planner is optimal even compared with overlapping covers and verifies the I/Q law for multipliers supported on the prescribed axes, with an unrestricted scalar. The search tries a single fresh label at each step and can still take exponential time. Its cost counts imaginary classes. A scalar-only input has cost zero and can use a scalar slot.

## Read the proofs

Start with [Results.lean](SedenionPG32/Results.lean). The classification quantifies over decidable coordinate predicates. A slot in a representation may carry a zero coefficient. This avoids an equality decision on Cauchy real names. The incidence theorem concerns invertible **binary linear** maps. The action preserves unsigned support geometry. An independent claim about multiplication signs would require a separate proof.

The finite sampling model is exact for the given bank. It does not establish identifiability of an arbitrary channel, a noise tolerance, latency or the number of transmissions on a particular device.

The [automated check](../../.github/workflows/lean-tower.yml) runs on a clean Ubuntu runner. Its security settings and the limits of kernel replay are recorded with the evidence.
