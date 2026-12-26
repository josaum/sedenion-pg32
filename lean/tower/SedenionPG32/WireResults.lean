import SedenionPG32.CDSameCuts

set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive Passes

variable {k n m : Nat} {l : Level} {S : V (stage k) → Prop} [DecidablePred S]

theorem minimal_exception (h : TwoRows k S) : MinimalBad S ↔ Spanning S 1 :=
  by exact badIff h

theorem hereditary_test (h : TwoRows k S) :
    (safeTest S = true ↔ Hereditary S) ∧ (Hereditary S ↔ ¬SevenCycle S) :=
  by exact ⟨safeSpec h,hereditaryIff h⟩

theorem tensor_blocks {P : V l → Prop} (h : Size {i // P i} m) :
    Blocks P m ∧ ∀ i j z0 : V l,
      entry i j z0 * entry i j z0 = if z0 = i ⊹ j then (1 : Int) else 0 :=
  by exact ⟨signedBlocks h,unsignedEntry⟩

theorem sign_obstruction (a b c : V l → Bool) (x y : V l) (p : x ≠ z) (q : y ≠ z) (d : x ≠ y) :
    ¬(∀ i j, s i j = (a i ^^ b j ^^ c (i ⊹ j))) :=
  by apply noSignGauge a b c x y p q d

theorem indistinguishable (r : Nat) :
    (Blocks easy 7 ∧ Blocks (demand 0) 7 ∧
      (Minimum easy 1 ∧ Maximum easy 1) ∧ (Minimum (demand 0) 4 ∧ Maximum (demand 0) 3)) ∧
    ∃ P Q : V (stage (3+r)) → Prop, Blocks P (7*2^r) ∧ Blocks Q (7*2^r) ∧
      (Minimum P (2^r) ∧ Maximum P (2^r)) ∧
      (Minimum Q (4*2^r) ∧ Maximum Q (3*2^r)) :=
  by exact ⟨sizes32,sameCuts r⟩

end SedenionPG32.CD.Ratio
