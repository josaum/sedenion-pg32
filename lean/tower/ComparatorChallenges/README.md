# Frozen reference statements

Run from `lean/tower` with Lean 4.34.1, Comparator, lean4export and landrun on PATH.

```sh
lake env comparator ComparatorChallenges/Tower.json
```

The configuration names nine declarations, allows no axioms, and leaves no definition holes. Both sides import the same lower library ending at `CDRightGraph`. The reference file never imports the solution module. Its nine proofs use shared lemmas so that even the reference contains no placeholders. The comparison checks exact agreement of the frozen statement types and their dependencies, audits the solution's axiom closure and replays the exported solution with Lean's kernel. This is a consistency and kernel check. Human review of the shared definitions and the mathematical interpretation remains essential. No second kernel is claimed.

Treat changes to the reference, shared definitions, tool pins or configuration as changes to the trusted specification. In particular, do not regenerate the reference from a modified solution. The regression test builds a separate, valid proof of the reversed first equivalence in a temporary directory and requires rejection on statement mismatch. A general build failure does not count as a successful negative test.

For assurance against hostile submissions, use an isolated runner, verified Landlock support and the upstream Comparator security precautions. The pinned Comparator uses best-effort Landlock. Check the diagnostic output before making any containment claim.
