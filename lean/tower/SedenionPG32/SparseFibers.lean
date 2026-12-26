import SedenionPG32.SparseSizes
-- Recursive index families reduce across stages during elaboration.
set_option backward.isDefEq.respectTransparency false

namespace SedenionPG32.CD.Sparse.Action
open GL (Fiber transport)

variable {k : Nat}
def branchWidth : Branch k (Label k) → Nat
  | .inl a | .inr (.inl a) => width k a
  | .inr (.inr u) => GL.width k u.val

theorem branch_fibers (h : ∀ t, Fiber (label k) t (width k t)) (q : Branch k (Label k)) :
    Fiber (branch (k:=k) (label k)) q (branchWidth q) := by
  rcases q with a|a|u
  · apply transport (r:=branch (k:=k) (label k)) (w:=.inl a) (h a) (fun x _ => .inl x)
      (fun _ e => congrArg Sum.inl e) (fun _ _ _ _ e => Sum.inl.inj e)
    rintro (x|x|x) e
    · exact ⟨x,Sum.inl.inj e,rfl⟩
    · cases e
    · cases e
  · apply transport (r:=branch (k:=k) (label k)) (w:=.inr (.inl a)) (h a) (fun x _ => .inr (.inl x))
      (fun _ e => congrArg (fun t => Sum.inr (Sum.inl t)) e)
      (fun _ _ _ _ e => Sum.inl.inj (Sum.inr.inj e))
    rintro (x|x|x) e
    · cases e
    · exact ⟨x,Sum.inl.inj (Sum.inr.inj e),rfl⟩
    · cases e
  · have nz : ∀ x, GL.tag k x = u.val → x ≠ z := fun x e d =>
      u.property (e.symm.trans ((GL.tag_zero k x).mpr d))
    apply transport (r:=branch (k:=k) (label k)) (w:=.inr (.inr u)) (GL.tag_fiber k u.val)
      (fun x e => .inr (.inr ⟨x,nz x e⟩))
      (fun _ e => congrArg (fun t => Sum.inr (Sum.inr t)) (Subtype.ext e))
      (fun _ _ _ _ e => congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj e)))
    rintro (x|x|x) e
    · cases e
    · cases e
    · exact ⟨x.val,congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj e)),rfl⟩

theorem fibers (k : Nat) (u : Label k) : Fiber (label k) u (width k u) := by
  induction k with
  | zero => exact seed_fiber u
  | succ k ih =>
    change Row k (Label k) at u
    rcases u with a|q|q
    · cases a
      refine ⟨fun _ => .inl (),fun _ => rfl,?_,?_⟩
      · exact (show ∀ i j : Fin 1, (.inl () : Layer k (Code k)) = .inl () → i = j
          from fun i j _ => Fin.ext ((Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)).trans
            (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)).symm))
      · intro x e
        change Layer k (Code k) at x
        rcases x with a|a|a
        · cases a; exact ⟨⟨0,Nat.zero_lt_succ 0⟩,rfl⟩
        · cases e
        · cases e
    · have z0 : width (k+1) (.inr (.inl q)) = branchWidth q := by rcases q with q|q|q <;> rfl
      rw [z0]
      apply transport (r:=label (k+1)) (w:=.inr (.inl q)) (branch_fibers ih q)
        (fun x _ => .inr (.inl x)) (fun _ e => congrArg (fun t => Sum.inr (Sum.inl t)) e)
        (fun _ _ _ _ e => Sum.inl.inj (Sum.inr.inj e))
      intro x e; change Layer k (Code k) at x
      rcases x with a|a|a
      · cases e
      · exact ⟨a,Sum.inl.inj (Sum.inr.inj e),rfl⟩
      · cases e
    · have z0 : width (k+1) (.inr (.inr q)) = branchWidth q := by rcases q with q|q|q <;> rfl
      rw [z0]
      apply transport (r:=label (k+1)) (w:=.inr (.inr q)) (branch_fibers ih q)
        (fun x _ => .inr (.inr x)) (fun _ e => congrArg (fun t => Sum.inr (Sum.inr t)) e)
        (fun _ _ _ _ e => Sum.inr.inj (Sum.inr.inj e))
      intro x e; change Layer k (Code k) at x
      rcases x with a|a|a
      · cases e
      · cases e
      · exact ⟨a,Sum.inr.inj (Sum.inr.inj e),rfl⟩

def Allowed (m : Nat) := m = 1 ∨ m = 7 ∨ m = 21 ∨ m = 28

theorem sizes (k : Nat) (u : Label k) : Allowed (width k u) := by
  have p : ∀ j t, Allowed (GL.width j t) := by
    intro j
    induction j with
    | zero => unfold Allowed; decide +kernel
    | succ j h =>
      intro t; change V (.next (level (j+1))) at t
      cases t <;> exact h _
  induction k with
  | zero => exact (show ∀ r : Fin 9, Allowed (seedWidth r) by unfold Allowed; decide +kernel) u
  | succ k ih =>
    change Row k (Label k) at u
    rcases u with _|(a|a|u)|(a|a|u)
    · exact .inl rfl
    · exact ih a
    · exact ih a
    · exact p k u.val
    · exact ih a
    · exact ih a
    · exact p k u.val

theorem onto (k : Nat) (u : Label k) : ∃ c, label k c = u := by
  obtain ⟨f,h,_⟩ := fibers k u
  have p : 0 < width k u := by
    rcases sizes k u with e|e|e|e <;> rw [e] <;> decide
  exact ⟨_,h ⟨0,p⟩⟩

end SedenionPG32.CD.Sparse.Action
