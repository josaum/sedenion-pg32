# Frozen reference statements

Run from `lean/tower` with Lean 4.34.1, Comparator, lean4export and landrun on PATH.

```sh
lake env comparator ComparatorChallenges/Tower.json
lake env comparator ComparatorChallenges/Adaptive.json
lake env comparator ComparatorChallenges/Ratio.json
lake env comparator ComparatorChallenges/Slim.json
```

| Reference | Solution | Last shared import | Targets |
|---|---|---|---|
| [Tower](Tower.lean) | [Results](../SedenionPG32/Results.lean) | `CDRightGraph` | 9 |
| [Adaptive](Adaptive.lean) | [AdaptiveResults](../SedenionPG32/AdaptiveResults.lean) | `CDAdaptiveIQ` | 5 |
| [Ratio](Ratio.lean) | [RatioResults](../SedenionPG32/RatioResults.lean) | `CDCredit` | 11 |
| [Slim](Slim.lean) | [SlimResults](../SedenionPG32/SlimResults.lean) | `CDSharpRows` | 9 |

Each configuration has an empty axiom allowlist and no definition holes. A reference never imports its own solution. The adaptive library builds on the original nine results. All four references have proofs using shared lemmas, so the reference files also contain no placeholders. Comparator checks agreement of the statement types and their dependencies, audits the solution's axiom closure and replays the exported solution with Lean's kernel. The four runs share the same kernel implementation. Review of the shared definitions, proof dependencies and mathematical interpretation remains essential.

Treat changes to the reference, shared definitions, tool pins or configuration as changes to the trusted specification. Preserve the frozen reference when modifying a solution. The [regression test](../scripts/regression.py) builds separate proofs of the reversed equivalences for `Real.two_sided`, `Adaptive.threshold`, `Ratio.asymptotic_iff` and `Ratio.equality_iff` in a temporary directory. Each comparison must fail with a statement mismatch naming the intended target. A general build failure does not count as a successful negative test.

For assurance against hostile submissions, use an isolated runner, verified Landlock support and the upstream Comparator security precautions. The pinned Comparator uses best-effort Landlock. Check the diagnostic output before making any containment claim.
