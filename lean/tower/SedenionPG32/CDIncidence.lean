import SedenionPG32.CDOrbits
namespace SedenionPG32.CD
open V
namespace Incidence

/-- Two indices lie on a common free block. The origin is included. -/
def Adj (k : Nat) (x y : V (stage k)) : Prop := ∃ b, carrier k b x ∧ carrier k b y

variable {k : Nat} {x y : V (stage k)}

theorem Adj.symm (h : Adj k x y) : Adj k y x := by
  obtain ⟨b,p,q⟩ := h; exact ⟨b,q,p⟩

theorem through (k : Nat) (x : V (stage k)) : ∃ b, carrier k b x := by
  induction k with
  | zero => exact ⟨(),True.intro⟩
  | succ k ih =>
    change V (.next (stage k)) at x
    cases x with
    | lo a =>
      obtain ⟨b,e⟩ := ih a; exact ⟨.inl b,e⟩
    | hi a =>
      by_cases h : a = z
      · subst a; exact ⟨.inr ⟨hi z,hi_ne _⟩,.inr (.inr (.inl rfl))⟩
      · exact ⟨.inr ⟨a,h⟩,.inr (.inr (.inr rfl))⟩

theorem neighbor (k : Nat) (x : V (stage k)) : ∃ y, Adj k x y ∧ y ≠ z ∧ y ≠ x := by
  obtain ⟨b,p⟩ := through k x
  obtain ⟨i,j,u,v,a,c,d⟩ := wide k b
  by_cases h : i = x
  · subst x; exact ⟨j,⟨b,p,v⟩,c,Ne.symm d⟩
  · exact ⟨i,⟨b,p,u⟩,a,h⟩

theorem baseline (a b : V (stage k)) : Adj (k+1) (lo a) (lo b) ↔ Adj k a b := by
  constructor
  · rintro ⟨c,p,q⟩
    change Block k ⊕ {u : V (stage k) // u ≠ z} at c
    cases c with
    | inl c => exact ⟨c,p,q⟩
    | inr u =>
      obtain ⟨c,v⟩ := through k u.val
      have r : carrier k c z := by
        have h := closed_block k c _ _ v v; rw [self_add] at h; exact h
      have m : ∀ i, vertical u.val (lo i) → carrier k c i := by
        intro i e; by_cases d : i = z
        · subst i; exact r
        · rw [only_old d e]; exact v
      exact ⟨c,m _ p,m _ q⟩
  · rintro ⟨c,p,q⟩; exact ⟨.inl c,p,q⟩

theorem upper_only {a : V (stage k)} (d : a ≠ z) {v : V (stage (k+1))}
    (h : Adj (k+1) (hi a) v) : vertical a v := by
  obtain ⟨b,p,q⟩ := h
  change Block k ⊕ {u : V (stage k) // u ≠ z} at b
  cases b with
  | inl b => exact False.elim p
  | inr u =>
    change vertical u.val (hi a) at p
    rcases p with e|e|e|e
    · exact False.elim (hi_ne _ e)
    · cases e
    · exact False.elim (d (hi.inj e))
    · rw [hi.inj e]; exact q

def top (k : Nat) : V (stage (k+1)) := hi z
theorem connects (k : Nat) (v : V (stage (k+1))) : Adj (k+1) (top k) v := by
  change V (.next (stage k)) at v
  cases v with
  | lo a =>
    by_cases h : a = z
    · subst a; exact ⟨.inr ⟨hi z,hi_ne _⟩,.inr (.inr (.inl rfl)),.inl rfl⟩
    · exact ⟨.inr ⟨a,h⟩,.inr (.inr (.inl rfl)),.inr (.inl rfl)⟩
  | hi a =>
    by_cases h : a = z
    · subst a; exact ⟨.inr ⟨hi z,hi_ne _⟩,.inr (.inr (.inl rfl)),.inr (.inr (.inl rfl))⟩
    · exact ⟨.inr ⟨a,h⟩,.inr (.inr (.inl rfl)),.inr (.inr (.inr rfl))⟩

theorem apex {v : V (stage (k+1))} (d : v ≠ z) (p : ∀ u, Adj (k+1) v u) : v = top k := by
  change V (.next (stage k)) at v
  cases v with
  | lo a =>
    obtain ⟨b,_,e,h⟩ := neighbor k a
    exact False.elim (h (only_old (fun w => d (congrArg lo w))
      (upper_only e (p (hi b)).symm)).symm)
  | hi a =>
    by_cases h : a = z
    · exact congrArg hi h
    obtain ⟨b,_,e,t⟩ := neighbor k a
    exact False.elim (t (only_old e (upper_only h (p (lo b)))))

def Low (k : Nat) (v : V (stage (k+1))) :=
  v ≠ top k ∧ ∃ u, Adj (k+1) v u ∧ u ≠ z ∧ u ≠ v ∧ u ≠ top k ∧ u ≠ v ⊹ top k

theorem low (a : V (stage k)) : Low k (lo a) := by
  obtain ⟨b,p,e,d⟩ := neighbor k a
  exact ⟨(by intro h; cases h), lo b,(baseline _ _).mpr p,lo_ne e,fun h => d (lo.inj h),
    (by intro h; cases h),(by intro h; cases h)⟩

theorem lower {v : V (stage (k+1))} (h : Low k v) : ∃ a : V (stage k), v = lo a := by
  change V (.next (stage k)) at v
  cases v with
  | lo a => exact ⟨a,rfl⟩
  | hi a =>
    obtain ⟨d,u,p,b,c,e,w⟩ := h
    have r : a ≠ z := fun m => d (congrArg hi m)
    rcases upper_only r p with t|t|t|t
    · exact False.elim (b t)
    · have l : hi a ⊹ top k = lo a := congrArg lo (add_z _)
      exact False.elim (w (t.trans l.symm))
    · exact False.elim (e t)
    · exact False.elim (c t)

theorem move_block (g : GL) (k : Nat) (a : Block k) :
    ∃ b, ∀ i, carrier k a i ↔ carrier k b (g.act k i) := by
  induction k with
  | zero => exact ⟨(),fun _ => Iff.rfl⟩
  | succ k ih =>
    change Block k ⊕ {u : V (stage k) // u ≠ z} at a
    cases a with
    | inl a =>
      obtain ⟨b,t⟩ := ih a
      refine ⟨.inl b,fun i => ?_⟩
      change V (.next (stage k)) at i
      cases i with
      | lo i => exact t i
      | hi => exact Iff.rfl
    | inr a =>
      let b : {u : V (stage k) // u ≠ z} := ⟨_,g.nz a.property⟩
      exact ⟨.inr b, GL.move_line (g:=g) (k:=k) (x:=a) (y:=b) rfl⟩

theorem preserves (g : GL) (h : Adj k x y) : Adj k (g.act k x) (g.act k y) := by
  obtain ⟨a,p,q⟩ := h
  obtain ⟨b,e⟩ := move_block g k a
  exact ⟨b,(e x).mp p,(e y).mp q⟩

end Incidence
end SedenionPG32.CD
