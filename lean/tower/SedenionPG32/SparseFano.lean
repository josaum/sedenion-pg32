import SedenionPG32.SparseHints
-- Recursive index families reduce across stages during elaboration.
set_option backward.isDefEq.respectTransparency false

namespace SedenionPG32.CD.Sparse.Action
open V
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

/-- Points, pairs, lines, triangles, the two complements of triples,
    the complements of pairs and points, and the plane. -/
def rep (r : Fin 9) (x : A) : Prop :=
  let m := tableAt [1,3,7,11,116,120,124,126,127] r.val 0
  (m >>> (index x).pred) % 2 = 1
instance repDec (r : Fin 9) : DecidablePred (rep r) := fun _ => by unfold rep; infer_instance
instance lineDec (r : Fin 9) : Decidable (Line (rep r)) := by unfold Line; infer_instance
def indicator (r : Fin 9) (x : A) := if x ≠ z ∧ rep r x then 1 else 0
def size (r : Fin 9) := vSum (indicator r)

theorem distinguish : ∀ r s : Fin 9,
    size r = size s → (Line (rep r) ↔ Line (rep s)) → r = s := by decide +kernel

theorem separate {r s : Fin 9} {g : GL} (h : Sends g (rep r) (rep s)) : r = s := by
  refine distinguish r s ?_ ⟨h.line,h.symm.line⟩
  apply Eq.trans _ (permute g 0 (indicator s))
  apply sum_eq; intro i
  unfold indicator
  by_cases d : i = z
  · subst i; rw [g.fixes,ite_eq_right (fun e => e.1 rfl),ite_eq_right (fun e => e.1 rfl)]
  · by_cases p : rep r i
    · rw [ite_eq_left ⟨d,p⟩,ite_eq_left ⟨g.nz d,(h i d).mp p⟩]
    · rw [ite_eq_right (fun e => p e.2),ite_eq_right (fun e => p ((h i d).mpr e.2))]

/-- The search that proposed the hints is outside the trusted argument. -/
theorem check_hints : ∀ v : V (stage 4), v ≠ z →
    ∀ x : A, x ≠ z → (raw v x ↔ rep (hint v).1 ((hint v).2.f x)) := by
  unfold raw
  decide +kernel

def kind (v : Direction 4) := (hint v.val).1

theorem normalized (v : Direction 4) : Sends (hint v.val).2 (seed v) (rep (kind v)) :=
  check_hints v.val v.property

theorem seed_orbits (a b : Direction 4) : Orbit (seed a) (seed b) ↔ kind a = kind b := by
  constructor
  · rintro ⟨g,h⟩; exact separate (((normalized a).symm.thenDo h).thenDo (normalized b))
  · intro e
    have u := normalized a; rw [e] at u
    exact ⟨_,u.thenDo (normalized b).symm⟩

theorem kind_onto (r : Fin 9) : ∃ v : Direction 4, kind v = r := by
  have p : ∀ r : Fin 9, Active (rep r) := by unfold Active; decide +kernel
  obtain ⟨a,h⟩ := seedCover (rep r) (p r)
  have t : Sends GL.unit (seed a) (rep r) := by
    intro i d; rw [GL.identity]; exact (h i d).symm
  exact ⟨a,separate ((normalized a).symm.thenDo t)⟩

end SedenionPG32.CD.Sparse.Action
