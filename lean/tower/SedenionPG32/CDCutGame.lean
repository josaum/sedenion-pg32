import SedenionPG32.CDShannon

/- A minimax certificate for sampling both shades of global binary cuts.
   The row player chooses a cut. The column player chooses two distinct
   imaginary labels. A separation pays two and an agreement pays one. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive

def payoff (f : Slot → Bool) (i j : Slot) : Nat :=
  if i = j then 0 else if f i = f j then 1 else 2

def off (d : Nat) (i j : Slot) := if i = j then 0 else d

def matrixSum (g : Slot → Slot → Nat) := sum7 (fun i => sum7 (g i))

theorem matrixLe {f g : Slot → Slot → Nat} (h : ∀ i j, f i j ≤ g i j) :
    matrixSum f ≤ matrixSum g := accumLe (fun i => accumLe (h i) 7) 7

theorem matrixAdd (f g : Slot → Slot → Nat) :
    matrixSum (fun i j => f i j + g i j) = matrixSum f + matrixSum g := by
  have eq (i) : sum7 (fun j => f i j + g i j) = sum7 (f i) + sum7 (g i) :=
    accumAdd (f i) (g i) 7
  let h := fun i j => f i j + g i j
  have e : matrixSum h = sum7 (fun i => sum7 (f i) + sum7 (g i)) :=
    Nat.le_antisymm (accumLe (fun i => Nat.le_of_eq (eq i)) 7)
      (accumLe (fun i => Nat.le_of_eq (eq i).symm) 7)
  exact e.trans (accumAdd (fun i => sum7 (f i)) (fun i => sum7 (g i)) 7)

theorem offSum (d : Nat) : matrixSum (off d) = 42*d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have eq (i j) : off (d+1) i j = off d i j + off 1 i j := by
      unfold off
      by_cases h : i = j
      · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h]
      rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]
    have e : matrixSum (off (d+1)) = matrixSum (fun i j => off d i j + off 1 i j) :=
      Nat.le_antisymm (matrixLe (fun i j => Nat.le_of_eq (eq i j)))
        (matrixLe (fun i j => Nat.le_of_eq (eq i j).symm))
    rw [e,matrixAdd,ih,Nat.mul_succ]
    rfl

set_option maxHeartbeats 6000000 in
theorem cutTable : ∀ a b c d e f g,
    matrixSum (payoff (flags a b c d e f g)) ≤ 66 := by decide +kernel

theorem cutBound (p : Slot → Bool) : matrixSum (payoff p) ≤ 66 := by
  let q := flags (p (slot 0)) (p (slot 1)) (p (slot 2)) (p (slot 3))
    (p (slot 4)) (p (slot 5)) (p (slot 6))
  have cases7 : ∀ i : Slot, i = slot 0 ∨ i = slot 1 ∨ i = slot 2 ∨ i = slot 3 ∨
      i = slot 4 ∨ i = slot 5 ∨ i = slot 6 := by decide +kernel
  have e (i) : p i = q i := by
    rcases cases7 i with g|g|g|g|g|g|g <;> subst i <;> rfl
  have b : matrixSum (payoff q) ≤ 66 := cutTable _ _ _ _ _ _ _
  refine Nat.le_trans (matrixLe ?_) b
  intro i j
  unfold payoff
  rw [e i,e j]; exact Nat.le_refl _

def earnings : List (Slot → Bool) → Slot → Slot → Nat
  | [], _, _ => 0
  | f :: fs, i, j => payoff f i j + earnings fs i j

theorem earned (fs : List (Slot → Bool)) : matrixSum (earnings fs) ≤ 66 * fs.length := by
  induction fs with
  | nil => exact Nat.le_refl _
  | cons f fs ih =>
    change matrixSum (fun i j => payoff f i j + earnings fs i j) ≤ 66 * (fs.length+1)
    rw [matrixAdd,Nat.mul_succ,Nat.add_comm _ 66]
    exact Nat.add_le_add (cutBound f) ih

theorem maximin (fs : List (Slot → Bool)) (d : Nat)
    (h : ∀ i j, i ≠ j → d ≤ earnings fs i j) : 7*d ≤ 11*fs.length := by
  have b : matrixSum (off d) ≤ matrixSum (earnings fs) := by
    apply matrixLe
    intro i j
    unfold off
    by_cases e : i = j
    · rw [ite_eq_left e]; exact Nat.zero_le _
    rw [ite_eq_right e]; exact h i j e
  rw [offSum] at b
  have c : (6*7)*d ≤ (6*11)*fs.length := Nat.le_trans b (earned fs)
  rw [Z.nat_mul_assoc,Z.nat_mul_assoc] at c
  exact Nat.le_of_mul_le_mul_left c (by decide)

def cutAt (u : Nat) (i : Slot) := form (GL.vec u) (GL.vec (i.val+1))

def fanoDeck := [cutAt 1,cutAt 2,cutAt 3,cutAt 4,cutAt 5,cutAt 6,cutAt 7]

theorem minimaxHit : fanoDeck.length = 7 ∧
    ∀ i j, i ≠ j → earnings fanoDeck i j = 11 := by decide +kernel

end SedenionPG32.CD.Ratio
