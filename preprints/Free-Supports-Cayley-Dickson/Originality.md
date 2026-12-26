# Originality audit · Free coordinate supports in the Cayley–Dickson tower

**Assessment dated 25 December 2026.** Prepared for the PG32 working manuscript. This is a mathematical priority screen and source comparison. It gives no assurance of worldwide priority, text uniqueness, patentability or publication readiness. It has not been independently peer reviewed.

## Editorial decision

Lead with the complete orbit invariant for arbitrary free supports and the optimal universal coordinate cover. State the ordinary support count as a consequence of the graph recursion. Give explicit credit for the closed-cell classification and for the recursion. Treat the real and complex channel identities as applications with stated assumptions.

| Claim under review | Closest evidence located | Recommended treatment |
|---|---|---|
| A mixed pair with unequal nonzero projections is obstructed | Moreno, Theorems 2.3 and 3.3, and Zhilina, Part I, Theorem 6.16 | Established algebraic precedent. The explicit binary witness and Lean proof are useful. |
| Block classification, closed-cell counts and linear group of order 168 | Agourakis and Agourakis, July 2026 | Prior results by the same project. Report the unbounded formalization and precise incidence hypothesis. |
| Right-compatibility graph, its doubling rule and the largest free set | Donahue, v3.0.0, T3a, T3b and T3d | Direct overlap. Cite prominently. Do not claim priority for the recursion or the maximum. |
| Exact count of all nonempty free imaginary supports | Short consequence of the published graph rule | Present as a corollary. Its earlier occurrence in project materials precludes crediting this port with discovery. |
| Complete orbit labels, fibre sizes and multiplicities for non-closed supports | Related Fano geometry in Levratti and Donahue. The classified objects differ. | Candidate contribution. The particular lifted binary linear action must appear in the claim. |
| Minimum number of possibly overlapping free coordinate supports covering every imaginary direction | Donahue's maximum clique and a separate greedy bound on a cross-conflict graph | Candidate contribution. Highlight the explicit incompatible transversal and the exact lower bound. |
| Reconstruction, joint Gram law and finite complex measurements | Classical orthogonal designs and polarization | Application of the constrained partition. Avoid a broad claim of a new principle of signal processing. |
| Cauchy names, the graph comparison and empty-axiom Lean development | Existing PG32 code and a separate Lean development by Donahue | A reproducible proof artifact. No priority claim about the first constructive reals, first formalization of the graph or first formalization of the algebras. |

## 1. Fix the object before comparing results

Use the usual real doubling $(a,b)(c,d)=(ac-d^*b,da+bc^*)$. At stage $k$ the dimension is $D=8\cdot2^k=2^n$. A support $S$ is a set of permitted **imaginary** indices. Coefficients are arbitrary and may vanish. The scalar is available independently. Freedom means that each nonzero allowed multiplier has zero kernel on both sides against **all** of the ambient algebra.

For the census, exclude the empty imaginary support. A closed cell is a nonzero binary subspace after adjoining the scalar index. For the sparse census, impose no binary closure. A support can be large or dense. The equivalence relation uses a single member of $\mathrm{GL}(3,2)$ on the three low bits with all upper bits fixed. This is a statement about unsigned coordinate indices. It makes no identification with the continuous automorphism group of the real algebra.

### The direct graph overlap

Alexander Stephen Donahue's [v3.0.0 metadata](https://github.com/0thernes/cayley-dickson-terrace-frontier/blob/7e2a03df34c91e57e4466758fc255456bfbff4af/CITATION.cff) dates that release to 28 November 2026. The [manuscript, T3a–T3d](https://github.com/0thernes/cayley-dickson-terrace-frontier/blob/7e2a03df34c91e57e4466758fc255456bfbff4af/paper/main.tex) and [Lean source, rightCompat_iff](https://github.com/0thernes/cayley-dickson-terrace-frontier/blob/7e2a03df34c91e57e4466758fc255456bfbff4af/lean/CDTerrace/HurwitzRupture.lean) supplied the closest direct comparison. This date is a release marker. It does not settle first discovery.

Write $e_i e_j=\sigma(i,j)e_{i\oplus j}$. For distinct $i,j$, put $b=c\oplus i\oplus j$. The right-compatibility edge condition is

$$
\forall c,\quad \sigma(c,i)\sigma(b,j)+\sigma(c,j)\sigma(b,i)=0 .
$$

The two terms are the only potentially contributing signed entries at the corresponding position in $R_i^\top R_j+R_j^\top R_i$. For nonzero imaginary axes, skew symmetry and conjugation convert this into the left anticommutator test. The scalar vertex is universal. A failed test gives a two-axis kernel witness by applying $L_i-L_j$ to a basis column where the two compositions agree. Hence

$$
S\text{ free in the ambient algebra}\iff S\cup\{0\}\text{ is a clique of the right graph}.
$$

[CDRightGraph.lean](../../lean/tower/SedenionPG32/CDRightGraph.lean) proves `pair`, `scalar` and `iff_compatible` for this restated sign condition. The ninth Comparator result, [RightGraph.ambient](../../lean/tower/SedenionPG32/Results.lean), connects the condition to the actual product on real names. This project uses its own binary indices and sign convention. No outside Lean module is imported or automatically translated. The correspondence with the external source was read and compared by hand. Equivalence of the two codebases has not been machine checked.

T3a gives two copies of the old graph. A cross edge joins projected indices $a,b$ just when $a=0$, $b=0$ or $a=b$. Thus one can count the allowed supports immediately. Excluding the scalar and setting aside the new high generator leaves a lower body, an upper body, a matched pair, or nothing. The generator is optional except for the empty body. This gives $F_0=127$ and $F_{k+1}=4F_k+2D-1$. This overlap is substantive even if an earlier item does not print the sequence $127,523,2123,\ldots$.

## 2. What remains a candidate contribution

### Orbit refinement

The Fano base has nine orbits on nonempty subsets. Singletons, pairs, collinear triples and independent triples have sizes $7,21,7,28$. Complementation supplies sizes $7,21,7,28$ for the complementary classes, and the whole set has size one. Under doubling, mark the high generator, then record the active side and its previous label. For a matched pair, retain the high part of its projection and the zero versus nonzero type of the three low bits. A witnessing group element lifts diagonally, proving sufficiency as well as necessity of the labels.

The resulting number of orbits satisfies $3(O_k+2^{k+1})=32\cdot4^k+1$. The counts by width are

$$
c_1=(5\cdot4^k+1)/3-2^k,\quad c_7=5\cdot4^k-2^k,\quad c_{21}=c_{28}=2\cdot4^k .
$$

The 16-dimensional check gives 39 orbits of 523 supports. By comparison there are 30 closed cells in six orbits. The orbit relation on all free supports, the realized labels and the complete distribution are the claim to review. The base calculation alone is elementary finite geometry.

### Universal cover

Donahue T3b maximizes the size of **one** clique, obtaining $n+5$ including the scalar. We seek the minimum size of a family of cliques covering **all** vertices. Adding the universal scalar to every clique identifies this with the imaginary-axis problem. For instance in dimension 32 the cardinality estimate from the maximum gives only $\lceil31/9\rceil=4$, which happens to be sharp. In dimension 64 it gives $\lceil63/10\rceil=7$ while the true minimum is eight.

Partition by the $k$ high bits. Each of the $2^k$ classes is free by the graph recursion. Pick $8a+1+\operatorname{parity}(a)$ from each class. Two chosen indices are incompatible at their first differing high bit. If their remaining high bits agree, opposite parity forces unequal projections. Consequently a clique meets this transversal at most once, even when cliques in the cover overlap. The witness is an independent set attaining the cover size, which also proves that the independence number equals $2^k$. The Lean statements give the compatible partition and the separated witnesses. The graph-theoretic equality is a consequence of those statements.

The greedy cover in Donahue's 32-dimensional argument bounds an independent set in a 16-vertex graph $H(S_{\rm lo})$ depending on the selected lower subset. That graph serves a restricted coordinate-subspace problem. This comparison concerns the full right-compatibility graph at every level. Restricted norm-multiplicativity with *both* factors in a selected subspace has different quantifiers from ambient freedom.

## 3. Earlier literature and sources examined

- P. B. Agourakis and D. C. Agourakis, [Zero-Divisor-Free Coordinate Cells in the Cayley–Dickson Tower](https://doi.org/10.5281/zenodo.21665205), 29 July 2026. The [DataCite abstract](https://api.datacite.org/dois/10.5281/zenodo.21665205) already states the three closed counts, tower stability and the group. It reports finite machine checks at $n=4,5,6$. The [earlier repository](https://github.com/josaum/sedenion-pg32/blob/0695c6140df8b6d4e9c930296b6a4d6def7246ab/lean/pg32/SedenionPG32/TriangularRootFreeCells.lean) is another point of comparison. The Zenodo full download was unavailable in this audit. No claim of absence in its appendices is justified. The separate equivariant-refinement problem lies outside this manuscript.
- G. Moreno, [Alternative elements in the Cayley–Dickson algebras](https://arxiv.org/abs/math/0404395), Theorems 2.3 and 3.3. Dependence of the outer entries of a vanishing middle associator and the characterization of alternative pure pairs explain the mixed obstruction. The present finite sign proof constructs a column witness.
- D. Biss, J. D. Christensen, D. Dugger and D. Isaksen, [Eigentheory of Cayley–Dickson algebras](https://arxiv.org/abs/0905.2987), Lemma 2.13 and Proposition 3.21. Basis alternativity and norm identities explain the operator background.
- S. Zhilina, [Orthogonality graphs of real Cayley–Dickson algebras, Part I](https://doi.org/10.1142/S0218196721500326), Theorem 6.16. See also [Part II](https://arxiv.org/abs/2608.28163), Corollary 3.21. In the ordinary real sequence, distinct nonzero projected axes in a mixed pair yield a zero divisor from the first doubling of the octonions onward. The vertices of the orthogonality graph are built from zero divisors. The compatibility graph here has basis indices as vertices.
- J. Kirshtein, [Automorphism groups of Cayley–Dickson loops](https://arxiv.org/abs/1102.5151), and the [Sounio project note](https://github.com/Sounio-lang/sounio/blob/ffce0e18993cd7da2867a1357fc314908a576943/docs/research/cd-tower-automorphism-freeze.md). Signed loop automorphisms and their induced index action must be distinguished from binary linear preservers of the relation of lying together in a free closed cell. The number 168 alone cannot establish novelty.
- G. Levratti, [Sign Structure, Automorphism Groups, and the ZD Zeta Function of Cayley–Dickson Algebras](https://doi.org/10.5281/zenodo.20397587), 26 May 2026. The public abstract reports orbits for zero-divisor configurations with signs. Their objects and orbit sizes differ from the four widths for free index sets. This comparison does not endorse an identification of a discrete symmetry group with all real algebra automorphisms.
- V. Tarokh, H. Jafarkhani and A. R. Calderbank, [Space-time block codes from orthogonal designs](https://doi.org/10.1109/18.771146), 1999. The sum-of-squares mechanism belongs to the orthogonal-design literature. Here the matrices must come from the same multiplier by coordinate restriction, recombine to its product and work on the entire ambient algebra.

## 4. Evidence and limits

The search used public mathematical literature and preprints, arXiv full text, DOI metadata, the PG32 repository and GitHub source comparisons. Search terms combined “Cayley–Dickson” and “sedenion” with “alternative elements”, “coordinate subspaces”, “right compatibility”, “clique cover”, “zero-divisor-free”, “free supports”, “GL(3,2)”, “Fano”, “orthogonal designs” and the counts 523 and 2,123. Formula comparison is more informative than sequence matching. A theorem stated using another convention or a recursive graph name may be missed. The comparison used the displayed versions and the accessible portions listed above. Absence from a search provides no proof of priority.

The project already had a standalone `CayleyDicksonIQ.lean` with SHA-256 `805984f59dc805edcca5ae2ec32b54b706defec778df98962abe017a721eef5c`. This port preserves that lineage, uses an explicit recursive list lookup for the 4.34.1 axiom audit and separates nine principal declarations from their shared lemmas. The graph comparison was added during this review. Integer identity proofs in `CDZ` credit the older PG32 development. The [proof map](../../lean/tower/docs/001.md) and [logs](../../lean/tower/evidence/README.md) support reproducibility.

No external theorem is used as an unproved hypothesis in the nine targets. The comparisons do not certify authorship, publication dates beyond the recorded metadata or priority. Before submission, confirm the byline, read the complete prior Zenodo package, seek independent review of the two candidate claims and disclose AI assistance. No physical accuracy or device benchmark is claimed.
