import SedenionPG32.CDUniversal
-- Recursive index families reduce across stages during elaboration.
set_option backward.isDefEq.respectTransparency false

namespace SedenionPG32.CD.Passes
open V

/-- One label per choice of all bits above the first three. -/
abbrev Tag (k : Nat) := V (level k)
def color : (k : Nat) → V (stage k) → Tag k
  | 0, _ => pt
  | k+1, lo x => lo (color k x)
  | k+1, hi x => hi (color k x)

def band (k : Nat) (t : Tag k) (i : V (stage k)) := color k i = t
instance bandDec (k : Nat) (t : Tag k) : DecidablePred (band k t) :=
  fun i => decEq (color k i) t

theorem count (k : Nat) : Size (Tag k) (2^k) := by
  have h : 2^depth (level k) = 2^k := by rw [depth_level]
  rw [← h]; exact ⟨_,index_numbers _⟩

theorem color_zero (k : Nat) : color k z = z := by
  induction k with
  | zero => rfl
  | succ k h => exact congrArg lo h

theorem band_compatible (k : Nat) (t : Tag k) : Compatible (band k t) := by
  induction k with
  | zero => exact compatible_mono (fun _ _ => True.intro) octonions
  | succ k ih =>
    apply (Sparse.split (k:=k) _).mpr
    change V (.next (level k)) at t
    cases t with
    | lo t =>
      refine ⟨compatible_mono (fun _ h => lo.inj h) (ih t),?_,?_⟩
      · intro i j h; change hi (color k i) = lo t at h; cases h
      · intro i j _ h; change hi (color k j) = lo t at h; cases h
    | hi t =>
      refine ⟨?_,compatible_mono (fun _ h => hi.inj h) (ih t),?_⟩
      · intro i j h; change lo (color k i) = hi t at h; cases h
      · intro i j h; change lo (color k i) = hi t at h; cases h

theorem band_free (k : Nat) (t : Tag k) : Real.TwoSided (band k t) :=
  (Real.two_sided _).mpr (band_compatible _ _)

/-- Alternating the low octonion direction at each high bit gives one
    member of a pairwise incompatible family in each band. -/
def witness : (k : Nat) → Bool → Tag k → V (stage k)
  | 0, false, _ => GL.vec 1
  | 0, true, _ => GL.vec 2
  | k+1, b, lo i => lo (witness k b i)
  | k+1, b, hi i => hi (witness k (!b) i)

theorem hit (k : Nat) (b : Bool) (i : Tag k) :
    color k (witness k b i) = i ∧ witness k b i ≠ z := by
  induction k generalizing b with
  | zero =>
    change V .base at i; cases i; cases b <;> exact ⟨rfl,by decide⟩
  | succ k ih =>
    change V (.next (level k)) at i
    cases i with
    | lo i => exact ⟨congrArg lo (ih b i).1,lo_ne (ih b i).2⟩
    | hi i => exact ⟨congrArg hi (ih (!b) i).1,hi_ne _⟩

theorem separated (k : Nat) (b : Bool) (i j : Tag k) : witness k b i ≠ witness k (!b) j := by
  induction k generalizing b with
  | zero => cases b <;> exact (by intro h; cases h)
  | succ k ih =>
    change V (.next (level k)) at i j
    intro e
    cases i <;> cases j
    · exact ih _ _ _ (lo.inj e)
    · cases e
    · cases e
    · exact ih _ _ _ (hi.inj e)

theorem incompatible (k : Nat) (b : Bool) (i j : Tag k) :
    ¬ Anti (witness k b i) (witness k b j) := by
  induction k generalizing b with
  | zero =>
    change V .base at i j; cases i; cases j
    intro h; have e := h z
    cases b <;> cases e
  | succ k ih =>
    change V (.next (level k)) at i j
    intro h
    cases i with
    | lo i =>
      cases j with
      | lo j => exact ih b i j (anti_lift.mp h)
      | hi j =>
        exact separated k b i j
          ((mixed_rigidity (hit k b i).2 (hit k (!b) j).2).mp h)
    | hi i =>
      cases j with
      | lo j =>
        exact separated k b j i
          ((mixed_rigidity (hit k b j).2 (hit k (!b) i).2).mp h.symm)
      | hi j =>
        exact ih (!b) i j
          ((Sparse.upperAnti (hit k (!b) i).2 (hit k (!b) j).2).mp h)

/-- Every free support, including overlapping ones, contains at most one witness. -/
theorem at_most_one {k : Nat} {S : V (stage k) → Prop} (p : Compatible S)
    (i j : Tag k) (a : S (witness k false i)) (b : S (witness k false j)) : i = j := by
  by_cases d : i = j
  · exact d
  have ne : witness k false i ≠ witness k false j := fun h => d
    ((hit k false i).1.symm.trans ((congrArg (color k) h).trans (hit k false j).1))
  exact False.elim (incompatible k false i j
    (p _ _ a b (hit k false i).2 (hit k false j).2 ne))

end SedenionPG32.CD.Passes
