import SedenionPG32.CDSchema

/- On the induced seven-cycle the strong square differs from independent
   copies. Row inequalities also certify the fractional edge cover with
   integer numerators and a common positive denominator. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive

def accum (f : Slot → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => accum f n + f (slot n)

def sum7 (f : Slot → Nat) := accum f 7

theorem accumAdd (f g : Slot → Nat) (n : Nat) :
    accum (fun i => f i + g i) n = accum f n + accum g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [accum,accum,accum,ih,Nat.add_add_add_comm]

theorem accumLe {f g : Slot → Nat} (e : ∀ i, f i ≤ g i) (n : Nat) :
    accum f n ≤ accum g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add ih (e _)

theorem rotateSum (f : Slot → Nat) : sum7 (fun i => f (nextSlot i)) = sum7 f := by
  change 0 + f (slot 1) + f (slot 2) + f (slot 3) + f (slot 4) + f (slot 5) +
      f (slot 6) + f (slot 0) = 0 + f (slot 0) + f (slot 1) + f (slot 2) +
      f (slot 3) + f (slot 4) + f (slot 5) + f (slot 6)
  rw [Nat.zero_add,Nat.zero_add,Nat.add_comm _ (f (slot 0))]
  repeat rw [Nat.add_assoc]

theorem edgeSum (f : Slot → Nat) :
    sum7 (fun i => f i + f (nextSlot i)) = 2 * sum7 f := by
  rw [Nat.two_mul]
  exact (accumAdd f (fun i => f (nextSlot i)) 7).trans
    (congrArg (fun x => sum7 f + x) (rotateSum f))

theorem uniformSum (t : Nat) : sum7 (fun _ => t) = 7*t := by
  have h (n : Nat) : accum (fun _ => t) n = n*t := by
    induction n with
    | zero => exact (Nat.zero_mul t).symm
    | succ n ih => rw [accum,ih,Nat.succ_mul]
  exact h 7

theorem coverLP (w : Slot → Nat) (d : Nat) (h : ∀ i, d ≤ w i + w (nextSlot i)) :
    7*d ≤ 2*sum7 w := by
  rw [← edgeSum,← uniformSum]; exact accumLe h 7

theorem packLP (w : Slot → Nat) (d : Nat) (h : ∀ i, w i + w (nextSlot i) ≤ d) :
    2*sum7 w ≤ 7*d := by
  rw [← edgeSum,← uniformSum]; exact accumLe h 7

def Code (X : Slot → Slot → Bool) := ∀ i j u v, X i u = true → X j v = true →
  (i = j ∨ Near i j) → (u = v ∨ Near u v) → i = j ∧ u = v

def mass (X : Slot → Slot → Bool) := sum7 (fun i => Adaptive.weight (X i))

theorem unite {p q : Slot → Bool} (h : ∀ u, p u = true → q u = true → False) :
    Adaptive.weight (fun i => p i || q i) = Adaptive.weight p + Adaptive.weight q := by
  unfold Adaptive.weight
  rw [← Sparse.Action.sum_add]
  apply Sparse.Action.sum_eq
  intro a
  have b (t : Prop) [Decidable t] : ∀ x y : Bool, (x = true → y = true → False) →
      GL.bit (t ∧ (x || y) = true) = GL.bit (t ∧ x = true) + GL.bit (t ∧ y = true) := by
    intro x y g
    cases x <;> cases y
    · change GL.bit (t ∧ false = true) = _
      unfold GL.bit; rw [ite_eq_right (fun v => Bool.false_ne_true v.2)]
    · unfold GL.bit
      rw [ite_eq_right (c:=t ∧ false = true) (fun v => Bool.false_ne_true v.2),Nat.zero_add]
      rfl
    · unfold GL.bit
      rw [ite_eq_right (c:=t ∧ false = true) (fun v => Bool.false_ne_true v.2)]
      rfl
    · exact False.elim (g rfl rfl)
  exact b _ _ _ (h (slot (index a)))

theorem rowCap {X : Slot → Slot → Bool} (h : Code X) (i : Slot) :
    Adaptive.weight (X i) + Adaptive.weight (X (nextSlot i)) ≤ 3 := by
  have nz : ∀ j : Slot, j ≠ nextSlot j := by decide +kernel
  have near : Near i (nextSlot i) := Or.inl rfl
  have sep (u) (p : X i u = true) (q : X (nextSlot i) u = true) : False :=
    nz i (h i _ u u p q (Or.inr near) (Or.inl rfl)).1
  rw [← unite sep]
  apply (seven _ _).1
  intro u v p q t
  have diff (a b) (x : X a u = true) (y : X b v = true) (w : a = b ∨ Near a b) :
      False := by
    have e := (h a b u v x y w (Or.inr t)).2
    subst v
    exact t.elim (fun z => nz u z.symm) (fun z => nz u z.symm)
  have yes : ∀ a b : Bool, (a || b) = true → a = true ∨ b = true := by decide +kernel
  rcases yes _ _ p with x|x <;> rcases yes _ _ q with y|y
  · exact diff _ _ x y (Or.inl rfl)
  · exact diff _ _ x y (Or.inr near)
  · exact diff _ _ x y (Or.inr (Or.inr rfl))
  · exact diff _ _ x y (Or.inl rfl)

theorem squareUpper (X : Slot → Slot → Bool) (h : Code X) : mass X ≤ 10 := by
  have q : 2 * mass X ≤ 7*3 := packLP _ _ (rowCap h)
  apply Nat.le_of_not_lt
  intro r
  exact (by decide : ¬2*11 ≤ 7*3) (Nat.le_trans (Nat.mul_le_mul_left 2 r) q)

def ten (i j : Slot) : Bool :=
  let y := j.val
  match i.val with
  | 0 | 2 => y == 4 || y == 6
  | 1 | 3 => y == 2
  | 4 => y == 0 || y == 5
  | 5 => y == 3
  | _ => y == 1

set_option maxHeartbeats 4000000 in
theorem squareLower : Code ten ∧ mass ten = 10 := by
  unfold Code
  decide +kernel

end SedenionPG32.CD.Ratio
