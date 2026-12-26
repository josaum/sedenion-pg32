import SedenionPG32.CDAdaptive

/- The induced graph off the zero low tail is the Cartesian product of a
   binary cube and a clique. More generally one can keep any lower stage. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Adaptive
open V Passes

variable {n : Level} {d k : Nat}

def Flip : {l : Level} → V l → V l → Prop
  | .base, pt, pt => False
  | .next _, lo i, lo j | .next _, hi i, hi j => Flip i j
  | .next _, lo i, hi j | .next _, hi i, lo j => i = j

def parity : {l : Level} → V l → Bool
  | .base, pt => false
  | .next _, lo i => parity i
  | .next _, hi i => !(parity i)

theorem flips {i j : V n} (h : Flip i j) : parity i ≠ parity j := by
  induction i with
  | pt => cases j; exact False.elim h
  | lo i ih =>
    cases j with
    | lo j => exact ih h
    | hi j =>
      change i = j at h; subst j
      change parity i ≠ !(parity i); cases parity i <;> decide
  | hi i ih =>
    cases j with
    | lo j =>
      change i = j at h; subst j
      change (!(parity i)) ≠ parity i; cases parity i <;> decide
    | hi j =>
      have p := ih (j:=j) h
      change (!(parity i)) ≠ !(parity j)
      revert p; cases parity i <;> cases parity j <;> decide

def attach (d : Nat) : (k : Nat) → Tag k → V (stage d) → V (stage (d+k))
  | 0, _, x => x
  | k+1, lo t, x => lo (attach d k t x)
  | k+1, hi t, x => hi (attach d k t x)

theorem attachNZ (t : Tag k) {i : V (stage d)} (a : i ≠ z) : attach d k t i ≠ z := by
  induction k with
  | zero => exact a
  | succ k ih =>
    change V (.next (level k)) at t
    cases t with
    | lo t => exact lo_ne (ih t)
    | hi t => exact hi_ne _

theorem attachEq (t u : Tag k) (i j : V (stage d)) :
    attach d k t i = attach d k u j ↔ t = u ∧ i = j := by
  refine ⟨?_,fun ⟨a,b⟩ => by cases a; cases b; rfl⟩
  induction k with
  | zero =>
    change V .base at t u; cases t; cases u; exact fun e => ⟨rfl,e⟩
  | succ k ih =>
    change V (.next (level k)) at t u
    intro e
    cases t with
    | lo t =>
      cases u with
      | lo u => obtain ⟨a,b⟩ := ih t u (lo.inj e); exact ⟨congrArg lo a,b⟩
      | hi u => cases e
    | hi t =>
      cases u with
      | lo u => cases e
      | hi u => obtain ⟨a,b⟩ := ih t u (hi.inj e); exact ⟨congrArg hi a,b⟩

theorem attachOnto (d k : Nat) (x : V (stage (d+k))) :
    ∃ t i, attach d k t i = x := by
  induction k with
  | zero => exact ⟨pt,x,rfl⟩
  | succ k ih =>
    change V (.next (stage (d+k))) at x
    cases x with
    | lo x => obtain ⟨t,i,e⟩ := ih x; exact ⟨lo t,i,congrArg lo e⟩
    | hi x => obtain ⟨t,i,e⟩ := ih x; exact ⟨hi t,i,congrArg hi e⟩

theorem antiDiag (i : V n) : ¬Anti i i := by
  intro h; have e := h z
  revert e; cases chain i i z <;> decide

theorem edgeAnti {i j : V n} (a : i ≠ z) (b : j ≠ z) :
    RightGraph.Edge i j ↔ Anti i j := by
  by_cases h : i = j
  · subst j; exact ⟨fun e => False.elim (e.1 rfl),fun e => False.elim (antiDiag i e)⟩
  exact RightGraph.pair a b h

theorem cartesian (t u : Tag k) {i j : V (stage d)} (a : i ≠ z) (b : j ≠ z) :
    Anti (attach d k t i) (attach d k u j) ↔
     (t = u ∧ Anti i j) ∨ (Flip t u ∧ i = j) := by
  induction k with
  | zero =>
    change V .base at t u; cases t; cases u
    exact ⟨fun h => .inl ⟨rfl,h⟩,fun h => h.elim And.right (fun w => False.elim w.1)⟩
  | succ k ih =>
    change V (.next (level k)) at t u
    cases t with
    | lo t =>
      cases u with
      | lo u =>
        have h := anti_lift.trans (ih t u)
        exact ⟨fun e => (h.mp e).imp (fun p => ⟨congrArg lo p.1,p.2⟩) id,
          fun e => h.mpr (e.imp (fun p => ⟨lo.inj p.1,p.2⟩) id)⟩
      | hi u =>
        have h := (mixed_rigidity (attachNZ t a) (attachNZ u b)).trans (attachEq t u i j)
        exact ⟨fun e => .inr (h.mp e),fun e =>
          e.elim (fun p => by cases p.1) h.mpr⟩
    | hi t =>
      cases u with
      | lo u =>
        have h := (mixed_rigidity (attachNZ u b) (attachNZ t a)).trans (attachEq u t j i)
        refine ⟨fun e => ?_,fun e => e.elim (fun p => by cases p.1) (fun p => ?_)⟩
        · obtain ⟨h1,h2⟩ := h.mp e.symm; exact .inr ⟨h1.symm,h2.symm⟩
        · exact (h.mpr ⟨Eq.symm p.1,p.2.symm⟩).symm
      | hi u =>
        have h := (Sparse.upperAnti (attachNZ t a) (attachNZ u b)).trans (ih t u)
        exact ⟨fun e => (h.mp e).imp (fun p => ⟨congrArg hi p.1,p.2⟩) id,
          fun e => h.mpr (e.imp (fun p => ⟨hi.inj p.1,p.2⟩) id)⟩

theorem octProduct (t u : Tag k) {i j : A} (a : i ≠ z) (b : j ≠ z) :
    RightGraph.Edge (attach 0 k t i) (attach 0 k u j) ↔
      (t = u ∧ i ≠ j) ∨ (Flip t u ∧ i = j) := by
  have e : Anti i j ↔ i ≠ j :=
    ⟨fun q r => antiDiag i (r ▸ q),octonions i j trivial trivial a b⟩
  exact ((edgeAnti (attachNZ t a) (attachNZ u b)).trans (cartesian t u a b)).trans
    ⟨fun h => h.imp (fun p => ⟨p.1,e.mp p.2⟩) id,fun h => h.imp (fun p => ⟨p.1,e.mpr p.2⟩) id⟩

end SedenionPG32.CD.Adaptive
