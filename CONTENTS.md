# PG32 manuscript map

This catalogue covers the tower formalization. The [repository overview](README.md) also lists the older papers and engineering artifacts. The organization follows the public [openai/math](https://github.com/openai/math) convention of grouping a manuscript, sources, a formalization catalogue and Comparator challenges. Family numbers are local to PG32. There is no claim of affiliation or endorsement.

## 001 · Nonassociative algebra and finite geometry

### [Free coordinate supports in the Cayley–Dickson tower](preprints/Free-Supports-Cayley-Dickson/FreeSupports.pdf)

At each dimension $D=8\cdot2^k$, classify all nonempty free imaginary supports under the diagonal $\mathrm{GL}(3,2)$ action. The possible orbit sizes are 1, 7, 21 and 28. A parity construction proves that exactly $D/8$ free supports are necessary and sufficient to cover all imaginary axes. For prescribed subsets the packing bound is always sharp in dimensions 8 and 16. Starting in dimension 32, explicit disjoint seven-cycles give an additive gap of $D/32$. An executable planner minimizes the number of classes for any decidable demand. A partition yields a joint Gram identity with exact recombination. The real and I/Q applications concern finite linear measurements.

| Item | Status |
|---|---|
| [Manuscript source and citation](preprints/Free-Supports-Cayley-Dickson/README.md) | Working draft for author review |
| [Originality audit](preprints/Free-Supports-Cayley-Dickson/Originality.md) | Earlier work and provisional claims separated |
| [Lean project](lean/tower/README.md) · [Formalization catalogue](lean/tower/formalization.yaml) | Lean 4.34.1, no package dependencies |
| [Statement map](lean/tower/docs/001.md) · [Comparator](lean/tower/ComparatorChallenges/README.md) | Fourteen reference statements with no placeholders or allowed axioms |
| [Reproduction evidence](lean/tower/evidence/README.md) | Local clean rebuild, CI replay and three negative controls |

The [earlier closed-cell preprint](https://doi.org/10.5281/zenodo.21665205) and [Donahue's right-compatibility graph](https://github.com/0thernes/cayley-dickson-terrace-frontier/blob/7e2a03df34c91e57e4466758fc255456bfbff4af/paper/main.tex) are the key starting points. Human review of the definitions, priority and authorship is pending.

## 002 · Covering, packing and codes

### [How large can the adaptive cover gap be?](lean/tower/docs/002.md)

The sharp bound $3\theta\le4\alpha$ holds through 64D. The tower admits exact parity replication, so a uniform sublinear error would imply the exact inequality in every dimension. The note gives necessary conditions on violations, a finite minimax certificate for the Fano cuts and a separate calculation for the strong square of the seven-cycle.

[Eleven additional statements](lean/tower/SedenionPG32/RatioResults.lean) · [Reference](lean/tower/ComparatorChallenges/Ratio.lean) · [Verification record](lean/tower/evidence/README.md)

## 003 · Stability and equality

### [Heptagon stability in the Cayley–Dickson tower](preprints/Heptagon-Stability/HeptagonStability.pdf)

At every stage, when each row uses at most two labels from $1,\ldots,7$ and no zero label, there is an induced union of $r$ disjoint seven-cycles with $3r\le\alpha$ and $10\theta\le13\alpha+r$. Equality in $3\theta\le4\alpha$ is equivalent to the existence of such an induced union with $\alpha=3r$. In fact the union must exhaust the graph.

[Ten targets](lean/tower/SedenionPG32/SlimResults.lean) · [Reference](lean/tower/ComparatorChallenges/Slim.lean) · [Proof map](lean/tower/docs/003.md) · [Source and originality review](preprints/Heptagon-Stability/)

## 004 · Minimal exceptions and multiplication signs

### [What the three cuts forget](lean/tower/docs/004.md)

In the two-label class, the minimal induced violations of $10\theta\le13\alpha$ are exactly seven-cycles. Two equal-size demands can have identical spectra across all three flattenings of the multiplication tensor and differ fourfold in cover cost. For arbitrary supports, a sign test certifies compatibility at every stage.

[Five targets on exceptions and cuts](lean/tower/SedenionPG32/WireResults.lean) · [Two targets on signs](lean/tower/SedenionPG32/ProbeResults.lean) · [Manuscript, pages 7–9](preprints/Heptagon-Stability/HeptagonStability.pdf)
