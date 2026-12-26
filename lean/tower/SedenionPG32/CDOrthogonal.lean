import SedenionPG32.CDSigns
namespace SedenionPG32.CD
open V
variable {n : Level} {i j : V n}

/-- Sign of L_i L_j on the column indexed by k. Both orders land on i+j+k. -/
def chain (i j k : V n) : Bool := s j k ^^ s i (j ⊹ k)
def Anti (i j : V n) : Prop := ∀ k, chain i j k = !(chain j i k)

theorem Anti.symm (h : Anti i j) : Anti j i := by
  intro k
  rw [h k, Bool.not_not]

theorem shiftBit : ∀ a b c d t : Bool, (a ^^ b) = !(c ^^ d) →
    ((t ^^ a) ^^ c) = !(b ^^ (t ^^ d)) := by decide

theorem shift_test {k : V n} (h : chain i j k = !(chain j i k)) :
    chain i j (j ⊹ k) = !(chain j i (j ⊹ k)) := by
  unfold chain
  rw [cancel, swap i j, (adj j k).1, (adj j (i ⊹ k)).1]
  exact shiftBit _ _ _ _ _ h

theorem test_low {u : V (.next n)} {b : V n}
    (h : ∀ c, chain u (hi b) (lo c) = !(chain (hi b) u (lo c))) :
    Anti u (hi b) := by
  intro k
  cases k with
  | lo c => exact h c
  | hi c =>
    have p := shift_test (h (b ⊹ c))
    change chain u (hi b) (hi (b ⊹ (b ⊹ c))) = !(chain (hi b) u (hi (b ⊹ (b ⊹ c)))) at p
    rw [cancel] at p
    exact p

theorem revBit : ∀ a b c d e x y : Bool,
    ((a ^^ b ^^ c ^^ x) ^^ (d ^^ c ^^ e ^^ y)) = ((a ^^ d ^^ b ^^ e) ^^ (x ^^ y)) := by decide

theorem rev_chain (a b c : V n) :
    (s c b ^^ s (b ⊹ c) a) =
      ((bar b ^^ bar a ^^ bar c ^^ bar (a ⊹ (b ⊹ c))) ^^ chain a b c) := by
  rw [reverse b c, reverse a (b ⊹ c)]
  exact revBit _ _ _ _ _ _ _

/-- Passing to the lower copy never creates or destroys anticommutation. -/
theorem anti_lift : Anti (lo i) (lo j) ↔ Anti i j := by
  constructor
  · exact fun h k => h (lo k)
  · intro h k
    cases k with
    | lo c => exact h c
    | hi c =>
      change (s c j ^^ s (j ⊹ c) i) = !(s c i ^^ s (i ⊹ c) j)
      rw [rev_chain, rev_chain j, swap i j, Bool.xor_comm (bar j) (bar i), h c, Bool.xor_not]

/-- The sign comparison of (e_b e_c)e_a with e_b(e_c e_a). -/
def Middle (b a c : V n) : Prop :=
  (s b c ^^ s (b ⊹ c) a) = (s c a ^^ s b (a ⊹ c))

theorem mixedBit : ∀ t u x y p q : Bool,
    ((t ^^ x) ^^ y) = !(p ^^ (u ^^ q)) ↔ (x ^^ y) = ((true ^^ t ^^ u ^^ p) ^^ q) := by decide

theorem mixed_test (a b c : V n) (ha : a ≠ z) :
    chain (lo a) (hi b) (lo c) = !(chain (hi b) (lo a) (lo c)) ↔ Middle b a c := by
  change ((bar c ^^ s b c) ^^ s (b ⊹ c) a) = !(s a c ^^ (bar (a ⊹ c) ^^ s b (a ⊹ c))) ↔ _
  unfold Middle
  rw [reverse a c, imag ha]
  exact mixedBit _ _ _ _ _ _

theorem mixed_iff (a b : V n) (ha : a ≠ z) :
    Anti (lo a) (hi b) ↔ ∀ c, Middle b a c := by
  constructor
  · exact fun h c => (mixed_test a b c ha).mp (h (lo c))
  · exact fun h => test_low (fun c => (mixed_test a b c ha).mpr (h c))

theorem vertical_base (ha : i ≠ z) : Anti (lo i) (hi z) := by
  apply (mixed_iff i z ha).mpr
  intro c
  unfold Middle
  rw [unitL, z_add, unitL, Bool.false_xor, Bool.xor_false]

theorem vertical_side (ha : i ≠ z) : Anti (lo i) (hi i) := by
  apply (mixed_iff i i ha).mpr
  intro c
  unfold Middle
  rw [(adj i c).2, (adj i c).1, imag ha]
  cases s i c <;> cases s c i <;> rfl

theorem vertical_top (ha : i ≠ z) : Anti (hi z) (hi i) := by
  apply test_low
  intro c
  change ((bar c ^^ s i c) ^^ (!bar (i ⊹ c) ^^ s (i ⊹ c) z)) =
      !((bar c ^^ s z c) ^^ (!bar (z ⊹ c) ^^ s (z ⊹ c) i))
  rw [unitR, unitL, z_add, reverse i c, imag ha]
  cases bar c <;> cases bar (i ⊹ c) <;> cases s i c <;> rfl

end SedenionPG32.CD
