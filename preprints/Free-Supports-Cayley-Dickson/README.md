# Free coordinate supports in the Cayley–Dickson tower

**Orbit classification and optimal covers by free supports**

Draft 2, dated 25 December 2026. Family [001](../../CONTENTS.md), nonassociative algebra and finite geometry.

[PDF](FreeSupports.pdf) · [XeLaTeX](FreeSupports.tex) · [Originality audit](Originality.md) · [Lean correspondence](../../lean/tower/docs/001.md) · [Reproduction](../../lean/tower/README.md)

A free support permits arbitrary real coefficients and tests both multiplication kernels on the entire ambient algebra. The main result gives a complete orbit label without XOR closure. A second result gives the minimum number of free supports needed to cover all imaginary axes. The new sections identify the dimensions in which every demand has a matching packing certificate. They give a counterexample in each higher dimension and an exact planner with a proof of optimality. The joint Gram identity is proved for partitions. A finite complex measurement model illustrates why relative phase can preserve energy and still prevent coherent reconstruction.

## Build

Use XeLaTeX with Latin Modern fonts, the TeX Live recommended and extra LaTeX packages, and the scientific, pictures (PGF/TikZ) and XeTeX packages. Run twice in this directory for references.

```sh
export SOURCE_DATE_EPOCH=1798200000 FORCE_SOURCE_DATE=1
xelatex -no-shell-escape -halt-on-error -interaction=nonstopmode FreeSupports.tex
xelatex -no-shell-escape -halt-on-error -interaction=nonstopmode FreeSupports.tex
```

## Citation status

Authors of the preceding [July paper](https://doi.org/10.5281/zenodo.21665205) are credited in the text. The extension awaits byline confirmation and independent review. Its preparation included AI assistance. No journal acceptance or new DOI is implied. For reproducibility, cite the exact Git commit used. A provisional record for this working copy follows.

```bibtex
@misc{PG32FreeSupportsDraft2026,
  title = {Free coordinate supports in the {Cayley--Dickson} tower},
  year = {2026},
  howpublished = {PG32 project working manuscript, 25 December},
  note = {Draft 2 for author review, accompanied by Lean 4.34.1 proofs},
  url = {https://github.com/josaum/sedenion-pg32}
}
```
