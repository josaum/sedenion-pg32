# Heptagon stability in the Cayley–Dickson tower

[Working manuscript](HeptagonStability.pdf) · [XeLaTeX source](HeptagonStability.tex) · [Originality review](Originality.md) · [Stability proofs](../../lean/tower/docs/003.md) · [Exceptions and signs](../../lean/tower/docs/004.md) · [Verification](../../lean/tower/evidence/README.md)

Research note 003, 26 December 2026. PG32 project draft for author review. AI-assisted derivation, writing and formalization. The byline and publication status require human review.

Theorem 1 proves a stability inequality and exact characterization of equality for arbitrary stages and at most two labels per row, excluding the zero low label. The exact domain and its sharp examples are part of the formalization. The equality cases consist entirely of disjoint seven-cycles. Pages 7–8 include the formal minimal exception, signed block identities, two families with different optima, and the sign-pairing test on arbitrary supports. The sharp bound for unrestricted demands remains open here from dimension 128.

The bipartite and arbitrary-palette extensions on page 5, the spectral and probability consequences of the finite witnesses, and the arithmetic transfer and conditional prime-log interpretation on page 9 are paper arguments. The two OpenAI Math families are external references. No external theorem is imported into the Lean project.

## Reproduction

The Lean package is in [lean/tower](../../lean/tower/README.md). The independent 32D census requires Python 3.10 or newer. The manuscript uses XeLaTeX, Latin Modern, unicode-math, titlesec, fancyhdr and TikZ. Rebuild in this directory.

```sh
export SOURCE_DATE_EPOCH=1798243200 FORCE_SOURCE_DATE=1
xelatex -no-shell-escape -halt-on-error -interaction=nonstopmode HeptagonStability.tex
xelatex -no-shell-escape -halt-on-error -interaction=nonstopmode HeptagonStability.tex
```

The [earlier paper](../Free-Supports-Cayley-Dickson/FreeSupports.pdf) develops the algebra and the replicated examples. [Note 002](../../lean/tower/docs/002.md) treats unrestricted demands through 64D.
