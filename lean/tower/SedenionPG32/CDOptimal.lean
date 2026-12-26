import SedenionPG32.CDPassCover
-- Recursive index families reduce across stages during elaboration.
set_option backward.isDefEq.respectTransparency false

namespace SedenionPG32.CD.Passes
open V Sparse.Action

variable {n : Level}

theorem select_finite {X : Type} (P : V n → X → Prop) (h : ∀ i, ∃ x, P i x) :
    ∃ f : V n → X, ∀ i, P i (f i) := by
  induction n with
  | base =>
    obtain ⟨x,p⟩ := h pt
    exact ⟨fun _ => x,fun i => by cases i; exact p⟩
  | next n ih =>
    obtain ⟨f,p⟩ := ih (fun i => P (lo i)) (fun i => h (lo i))
    obtain ⟨g,q⟩ := ih (fun i => P (hi i)) (fun i => h (hi i))
    let c : V (.next n) → X := fun
      | lo i => f i
      | hi i => g i
    refine ⟨c,fun i => ?_⟩
    cases i with
    | lo i => exact p i
    | hi i => exact q i

theorem ones (n : Level) : vSum (fun _ : V n => 1) = 2^depth n := by
  induction n with
  | base => rfl
  | next n ih => exact (congrArg (fun a => a+a) ih).trans (dbl _).symm

def below (f : V n → Nat) (m : Nat) (i : V n) : Nat := if f i < m then 1 else 0
def bucket (f : V n → Nat) (m : Nat) (i : V n) : Nat := if f i = m then 1 else 0

theorem capacity (f : V n → Nat) (inj : ∀ i j, f i = f j → i = j) (m : Nat) :
    vSum (below f m) ≤ m := by
  induction m with
  | zero =>
    have h : ∀ i, below f 0 i = 0 := fun i => ite_eq_right (Nat.not_lt_zero _)
    rw [sum_zero h]; exact Nat.le_refl _
  | succ m ih =>
    have p : ∀ i, below f (m+1) i = below f m i + bucket f m i := by
      intro i; unfold below bucket
      by_cases h : f i = m
      · rw [h,ite_eq_left (Nat.lt_succ_self _),ite_eq_right (Nat.lt_irrefl _),ite_eq_left rfl]
      by_cases t : f i < m
      · rw [ite_eq_left (Nat.lt_succ_of_lt t),ite_eq_left t,ite_eq_right h]
      have u : ¬ f i < m+1 := fun w => t (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ w) h)
      rw [ite_eq_right u,ite_eq_right t,ite_eq_right h]
    have q : vSum (bucket f m) ≤ 1 := by
      cases scan (fun i => f i ≠ m) with
      | inl a =>
        have e : ∀ i, bucket f m i = 0 := fun i => ite_eq_right (a i)
        rw [sum_zero e]; exact Nat.zero_le _
      | inr a =>
        obtain ⟨j,h⟩ := a
        have d : f j = m := by
          by_cases u : f j = m
          · exact u
          · exact False.elim (h u)
        have v : ∀ i, i ≠ j → bucket f m i = 0 :=
          fun i w => ite_eq_right (fun e => w (inj _ _ (e.trans d.symm)))
        rw [sum_point _ _ v,bucket,ite_eq_left d]; exact Nat.le_refl _
    rw [sum_eq p,sum_add]; exact Nat.add_le_add ih q

theorem cube_bound (f : V n → Nat) (inj : ∀ i j, f i = f j → i = j)
    (m : Nat) (h : ∀ i, f i < m) : 2^depth n ≤ m := by
  have p : ∀ i, below f m i = 1 := fun i => ite_eq_left (h i)
  have u := capacity f inj m
  rw [sum_eq p,ones] at u; exact u

/-- The supports may overlap and need not be XOR-closed. The cost counts
    supports whose entire coordinate subspace is required to be free. -/
def Covers (k : Nat) {X : Type} (S : X → V (stage k) → Prop) :=
  (∀ x, Compatible (S x)) ∧ (∀ i, i ≠ z → ∃ x, S x i)

theorem lower_bound (k : Nat) {X : Type} {m : Nat} (num : Size X m)
    {S : X → V (stage k) → Prop} (c : Covers k S) : 2^k ≤ m := by
  obtain ⟨g,p⟩ := num
  obtain ⟨f,q⟩ := select_finite (n:=level k) (fun i x => S x (witness k false i))
    (fun i => c.2 _ (hit k false i).2)
  have a : ∀ i j, g (f i) = g (f j) → i = j := by
    intro i j e
    have r := p.inj _ _ e
    exact at_most_one (c.1 (f i)) i j (q i) (by rw [r]; exact q j)
  have z0 := cube_bound (fun i => g (f i)) a m (fun i => p.lt _)
  rw [depth_level] at z0; exact z0

theorem optimal (k : Nat) : Size (Tag k) (2^k) ∧ Covers k (band k) ∧
    (∀ a, Real.TwoSided (band k a)) ∧
    ∀ (X : Type) (m : Nat) (S : X → V (stage k) → Prop), Size X m →
      (∀ x, Real.TwoSided (S x)) →
      (∀ i, i ≠ z → ∃ x, S x i) → 2^k ≤ m := by
  refine ⟨count k,⟨band_compatible k,fun i _ => ⟨color k i,rfl⟩⟩,band_free k,?_⟩
  intro X m S p h u
  refine lower_bound k p (S:=S) ⟨?_,u⟩
  -- Necessity only uses finite lists already known to lie in the support.
  -- No membership decision for an arbitrary competing cover is needed.
  intro x
  apply (Real.free_iff false (S x)).mp
  intro r t v ne y e
  have a := ((Real.dense_both (S x)).mp (h x)).1
  exact a (Real.realize r t) (Real.realize_on r v)
    (fun f => ne ((Real.null_iff r v).mp f)) y
    (fun i => (Real.dense_product false r t y i).trans (e i))

end SedenionPG32.CD.Passes
