import SedenionPG32.CDOrbits
-- Recursive index families reduce across stages during elaboration.
set_option backward.isDefEq.respectTransparency false

namespace SedenionPG32.CD.GL
open V
theorem short_nonzero (k : Nat) : Size {i : V (level k) // i ≠ z} (2^(k)-1) := by
  have eq : 2^k-1 = 2^depth (level k)-1 := by rw [depth_level]
  rw [eq]
  have p := index_numbers (level k)
  have pos : ∀ x : {i : V (level k) // i ≠ z}, 0 < index x.val := by
    intro x
    have e : index x.val ≠ 0 := fun t => x.property (p.inj _ _ (t.trans index_z.symm))
    exact Nat.pos_of_ne_zero e
  refine ⟨fun x => (index x.val).pred, ?_, ?_, ?_⟩
  · intro x
    have h := bound x.val
    have t := pos x
    have e := Nat.succ_pred_eq_of_pos t
    have v := Nat.succ_pred_eq_of_pos (Nat.two_pow_pos (depth (level k)))
    apply Nat.lt_of_succ_lt_succ
    change (index x.val).pred.succ < (2^depth (level k)).pred.succ
    rw [e,v]; exact h
  · intro x y h
    apply Subtype.ext
    apply p.inj
    exact (Nat.succ_pred_eq_of_pos (pos x)).symm.trans
      ((congrArg Nat.succ h).trans (Nat.succ_pred_eq_of_pos (pos y)))
  · intro i h
    have v := Nat.succ_pred_eq_of_pos (Nat.two_pow_pos (depth (level k)))
    have u : i.succ < (2^depth (level k)).pred.succ := Nat.succ_lt_succ h
    rw [v] at u
    obtain ⟨j,hj⟩ := p.onto _ u
    have d : j ≠ z := by
      intro e; subst j; rw [index_z] at hj; cases hj
    exact ⟨⟨j,d⟩,congrArg Nat.pred hj⟩


def orbitCount : Nat → Nat
  | 0 => 3
  | k+1 => orbitCount k + (2^(k+1) + (2^(k+1)-1))

theorem raw_count (k : Nat) : Size (Label k) (orbitCount k) := by
  induction k with
  | zero => exact ⟨@Fin.val 3, fun i => i.isLt, fun _ _ h => Fin.ext h, fun i h => ⟨⟨i,h⟩,rfl⟩⟩
  | succ k ih =>
    have s : Size (Tag k) (2^(k+1)) := by
      rw [← depth_level (k+1)]
      exact ⟨_,index_numbers _⟩
    exact ih.sum (s.sum (short_nonzero (k+1)))

theorem orbit_formula (k : Nat) : orbitCount k = 2^(k+2) - (k+3) + 2 := by
  have inv : orbitCount k + (k+3) = 2^(k+2) + 2 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change orbitCount k + (2^(k+1) + (2^(k+1)-1)) + (k+3+1) = 2^(k+2+1) + 2
      rw [pred_dbl, plus_step _ _ _ (Nat.two_pow_pos _), ih, Nat.add_right_comm _ 2, dbl (k+2)]
  have h : k+3 ≤ 2^(k+2) := Nat.lt_two_pow_self
  have p : (2^(k+2) - (k+3) + 2) + (k+3) = orbitCount k + (k+3) := by
    rw [Nat.add_right_comm _ 2, restore h, inv]
  exact ((congrArg (· - (k+3)) p).trans (erase_right _ _)).symm.trans (erase_right _ _)

theorem count (k : Nat) : Size (Label k) (2^(k+2) - (k+3) + 2) := by
  rw [← orbit_formula]; exact raw_count k

/-- A fiber is enumerated bijectively, including a proof of exhaustion. -/
def Fiber {X Y : Type} (q : X → Y) (y : Y) (n : Nat) : Prop :=
  ∃ f : Fin n → X, (∀ i, q (f i) = y) ∧ (∀ i j, f i = f j → i = j) ∧
    ∀ x, q x = y → ∃ i, f i = x

theorem transport {X Y U W : Type} {q : X → Y} {r : U → W} {y : Y} {w : W} {n : Nat}
    (h : Fiber q y n) (f : ∀ x, q x = y → U)
    (ok : ∀ x e, r (f x e) = w)
    (inj : ∀ x e a b, f x e = f a b → x = a)
    (onto : ∀ u, r u = w → ∃ x e, f x e = u) : Fiber r w n := by
  obtain ⟨c,m,d,p⟩ := h
  refine ⟨fun i => f _ (m i),fun i => ok _ _,fun i j a => d i j (inj _ _ _ _ a),?_⟩
  intro u e
  obtain ⟨x,a,t⟩ := onto u e
  obtain ⟨i,b⟩ := p x a; subst x; exact ⟨i,t⟩

def width : (k : Nat) → Tag k → Nat
  | 0, lo _ => 1
  | 0, hi _ => 7
  | k+1, lo t | k+1, hi t => width k t

def mult : (k : Nat) → Label k → Nat
  | 0, i => if i.val < 2 then 7 else 1
  | k+1, .inl y => mult k y
  | k+1, .inr (.inl t) => width k t
  | k+1, .inr (.inr t) => width k t.val

local instance (priority := high) exFin : {m : Nat} → (P : Fin m → Prop) →
    [DecidablePred P] → Decidable (∃ i, P i)
  | 0, _, _ => isFalse (fun ⟨i,_⟩ => Nat.not_lt_zero _ i.isLt)
  | m+1, P, d =>
    match d ⟨0,Nat.zero_lt_succ _⟩ with
    | isTrue p => isTrue ⟨_,p⟩
    | isFalse p =>
      match @exFin m (fun i => P i.succ) (fun i => d i.succ) with
      | isTrue h => isTrue (by obtain ⟨i,e⟩ := h; exact ⟨i.succ,e⟩)
      | isFalse h => isFalse (by
        intro t; obtain ⟨⟨k,e⟩,a⟩ := t
        cases k with
        | zero => exact p a
        | succ k => exact h ⟨⟨k,Nat.lt_of_succ_lt_succ e⟩,a⟩)

def Table {X Y : Type} (q : X → Y) (y : Y) {n : Nat} (f : Fin n → X) :=
  (∀ i, q (f i) = y) ∧ (∀ i j, f i = f j → i = j) ∧ ∀ x, q x = y → ∃ i, f i = x

theorem tag_fiber (k : Nat) (t : Tag k) : Fiber (tag k) t (width k t) := by
  induction k with
  | zero =>
    change V (.next .base) at t
    cases t with
    | lo p =>
      cases p
      exact ⟨fun _ => z, show Table (tag 0) (lo pt) (fun _ : Fin 1 => z) by unfold Table; decide +kernel⟩
    | hi p =>
      cases p
      exact ⟨fun i => vec (i.val+1),
        show Table (tag 0) (hi pt) (fun i : Fin 7 => vec (i.val+1)) by unfold Table; decide +kernel⟩
  | succ k ih =>
    change V (.next (level (k+1))) at t
    cases t with
    | lo t =>
      apply transport (r:=tag (k+1)) (w:=lo t) (ih t) (fun x _ => lo x) (fun _ e => congrArg lo e)
        (fun _ _ _ _ e => lo.inj e)
      intro u e
      change V (.next (stage k)) at u
      cases u with
      | lo a => exact ⟨a,lo.inj e,rfl⟩
      | hi => cases e
    | hi t =>
      apply transport (r:=tag (k+1)) (w:=hi t) (ih t) (fun x _ => hi x) (fun _ e => congrArg hi e)
        (fun _ _ _ _ e => hi.inj e)
      intro u e
      change V (.next (stage k)) at u
      cases u with
      | hi a => exact ⟨a,hi.inj e,rfl⟩
      | lo => cases e

def baseList (t : Fin 3) (i : Fin (mult 0 t)) : Fin 15 :=
  let a := 7*t.val + i.val
  if p : a < 15 then ⟨a,p⟩ else ⟨0,by decide⟩

theorem fibers (k : Nat) (t : Label k) : Fiber (label k) t (mult k t) := by
  induction k with
  | zero =>
    have b : ∀ a : Fin 3, Table rank a (baseList a) := by unfold Table; decide +kernel
    exact ⟨_,b t⟩
  | succ k ih =>
    change Label k ⊕ (Tag k ⊕ {t : Tag k // t ≠ z}) at t
    rcases t with y|t|t
    · apply transport (r:=label (k+1)) (w:=.inl y) (ih y) (fun x _ => Sum.inl x) (fun _ e => congrArg Sum.inl e)
        (fun _ _ _ _ e => Sum.inl.inj e)
      intro u e
      change Cell k ⊕ (V (stage k) ⊕ {u : V (stage k) // u ≠ z}) at u
      rcases u with x|x|x
      · exact ⟨x,Sum.inl.inj e,rfl⟩
      · cases e
      · cases e
    · apply transport (r:=label (k+1)) (w:=.inr (.inl t)) (tag_fiber k t) (fun x _ => Sum.inr (Sum.inl x))
        (fun _ e => congrArg (fun a => Sum.inr (Sum.inl a)) e)
        (fun _ _ _ _ e => Sum.inl.inj (Sum.inr.inj e))
      intro u e
      change Cell k ⊕ (V (stage k) ⊕ {u : V (stage k) // u ≠ z}) at u
      rcases u with x|x|x
      · cases e
      · exact ⟨x,Sum.inl.inj (Sum.inr.inj e),rfl⟩
      · cases e
    · have nz' : ∀ x, tag k x = t.val → x ≠ z :=
        fun x e d => t.property (e.symm.trans ((tag_zero k x).mpr d))
      apply transport (r:=label (k+1)) (w:=.inr (.inr t)) (tag_fiber k t.val) (fun x e => Sum.inr (Sum.inr ⟨x,nz' x e⟩))
        (fun _ e => congrArg (fun a => Sum.inr (Sum.inr a)) (Subtype.ext e))
        (fun _ _ _ _ e => congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj e)))
      intro u e
      change Cell k ⊕ (V (stage k) ⊕ {u : V (stage k) // u ≠ z}) at u
      rcases u with x|x|x
      · cases e
      · cases e
      · exact ⟨x.val,congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj e)),rfl⟩

theorem one_seven (k : Nat) (t : Label k) : mult k t = 1 ∨ mult k t = 7 := by
  have p : ∀ n u, width n u = 1 ∨ width n u = 7 := by
    intro n
    induction n with
    | zero => decide +kernel
    | succ n ih =>
      intro u; change V (.next (level (n+1))) at u
      cases u <;> exact ih _
  induction k with
  | zero => exact (show ∀ u : Fin 3, mult 0 u = 1 ∨ mult 0 u = 7 by decide +kernel) t
  | succ k ih =>
    change Label k ⊕ (Tag k ⊕ {t : Tag k // t ≠ z}) at t
    rcases t with y|u|u
    · exact ih y
    · exact p k u
    · exact p k u.val

theorem onto (k : Nat) (t : Label k) : ∃ c, label k c = t := by
  obtain ⟨f,h,_⟩ := fibers k t
  have p : 0 < mult k t := by
    rcases one_seven k t with e|e <;> rw [e] <;> decide
  exact ⟨_,h ⟨0,p⟩⟩

end SedenionPG32.CD.GL
