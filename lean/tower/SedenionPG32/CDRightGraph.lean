import SedenionPG32.CDIQGain

namespace SedenionPG32.CD.RightGraph
open V
variable {n : Level}

/- The pointwise condition of Donahue's rightCompat_iff, expressed with our
   sign bits (true means minus) and binary-tree indices. No external imports.
   Source and convention comparison in the accompanying originality audit. -/
def Edge (i j : V n) : Prop :=
  i ≠ j ∧ ∀ c, (s c i ^^ s (c ⊹ (i ⊹ j)) j) = !(s c j ^^ s (c ⊹ (i ⊹ j)) i)

def Clique (S : V n → Prop) : Prop :=
  ∀ i j, (i = z ∨ S i) → (j = z ∨ S j) → i ≠ j → Edge i j

theorem point (i j c : V n) (h : i ≠ z) :
    (s c j ^^ s (c ⊹ (i ⊹ j)) i) =
    (true ^^ ((bar j ^^ bar i ^^ bar c ^^ bar (i ⊹ (j ⊹ c))) ^^ chain i j c)) := by
  have e : c ⊹ (i ⊹ j) = i ⊹ (j ⊹ c) := by
    rw [swap,comm c j]
  rw [e,(adj i (j ⊹ c)).2,imag h,← Bool.xor_assoc,Bool.xor_comm (s c j),
      Bool.xor_assoc,rev_chain,imag h]

theorem pair {i j : V n} (a : i ≠ z) (b : j ≠ z) (d : i ≠ j) :
    Edge i j ↔ Anti i j := by
  have each (c : V n) :
      ((s c i ^^ s (c ⊹ (i ⊹ j)) j) = !(s c j ^^ s (c ⊹ (i ⊹ j)) i)) ↔
        chain i j c = !(chain j i c) := by
    rw [point i j c a,comm i j,point j i c b,swap j i c,Bool.xor_comm (bar j) (bar i)]
    generalize (bar i ^^ bar j ^^ bar c ^^ bar (i ⊹ (j ⊹ c))) = t
    cases t <;> cases chain i j c <;> cases chain j i c <;> decide
  exact ⟨fun u c => (each c).mp (u.2 c),fun u => ⟨d,fun c => (each c).mpr (u c)⟩⟩

theorem scalar {i : V n} (h : i ≠ z) : Edge z i ∧ Edge i z := by
  refine ⟨⟨Ne.symm h,?_⟩,⟨h,?_⟩⟩
  · intro c
    rw [z_add,unitR,unitR,comm c i,(adj i c).2,imag h]
    cases s c i <;> decide
  · intro c
    rw [add_z,unitR,unitR,comm c i,(adj i c).2,imag h]
    cases s c i <;> decide

theorem iff_compatible (S : V n → Prop) : Clique S ↔ Compatible S := by
  constructor
  · exact fun g i j a b x y d => (pair x y d).mp (g i j (.inr a) (.inr b) d)
  intro g i j p q d
  by_cases h : i = z
  · subst i; exact (scalar (Ne.symm d)).1
  by_cases t : j = z
  · subst j; exact (scalar d).2
  exact (pair h t d).mpr (g i j (p.resolve_left h) (q.resolve_left t) h t d)

end SedenionPG32.CD.RightGraph
