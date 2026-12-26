import SedenionPG32.CDDensity

/- Eleven adaptive cuts. Separate one nominated pair ten times and
   every other pair six times. The list is a certificate, independent of search. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive Passes

variable {k n m : Nat} {S : V (stage k) → Prop} [DecidablePred S]

def move (a b i : A) := if i = a then b else if i = b then a else i

def relabel (x y i : A) :=
  move (move x (GL.vec 1) y) (GL.vec 2) (move x (GL.vec 1) i)

def stencil (mask : Nat) (i : A) : Bool := (((2*mask) >>> index i) % 2 == 1)

def deck (x y : A) : List (A → Bool) :=
  [3,14,22,25,29,37,42,45,49,54,58].map fun d i => stencil d (relabel x y i)

def pay : List (A → Bool) → ((A → Bool) → Nat) → Nat
  | [], _ => 0
  | f::fs, g => g f + pay fs g

theorem payLe (l : List (A → Bool)) {g h : (A → Bool) → Nat} (d : ∀ f, g f ≤ h f) :
    pay l g ≤ pay l h := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons f l ih => exact Nat.add_le_add (d f) ih

theorem payAdd (l : List (A → Bool)) (g h : (A → Bool) → Nat) :
    pay l (fun f => g f + h f) = pay l g + pay l h := by
  induction l with
  | nil => rfl
  | cons f l ih => rw [pay,pay,pay,ih,Nat.add_add_add_comm]

theorem payConst (l : List (A → Bool)) (a : Nat) : pay l (fun _ => a) = l.length*a := by
  induction l with
  | nil => rw [pay,List.length_nil,Nat.zero_mul]
  | cons f l ih => rw [pay,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

def reward (i j : A) (f : A → Bool) := if f i = f j then 1 else 2

def ActualPair (i j : A) := i ≠ z ∧ j ≠ z ∧ i ≠ j

instance pairDec (i j : A) : Decidable (ActualPair i j) := by unfold ActualPair; infer_instance

set_option maxHeartbeats 3000000 in
theorem separated17 : ∀ x y i j : A, ActualPair x y → ActualPair i j →
    17 ≤ pay (deck x y) (reward i j) := by decide +kernel

theorem separated21 : ∀ x y : A, ActualPair x y →
    pay (deck x y) (reward x y) = 21 := by decide +kernel

theorem rewardBound (S : A → Prop) [DecidablePred S] {i j : A} (a : S i) (b : i ≠ z)
    (c : S j) (d : j ≠ z) (f : A → Bool) : reward i j f ≤ both 0 S f := by
  unfold reward
  by_cases h : f i = f j
  · rw [ite_eq_left h]
    have g := oneBoth S f
    have act : Active S := ⟨i,a,b⟩
    unfold GL.bit at g; rw [ite_eq_left act] at g; exact g
  rw [ite_eq_right h]
  have x : 1 ≤ score 0 S f (f i) := oneHit a b _
  have y : 1 ≤ score 0 S f (f j) := oneHit c d _
  unfold both
  cases g : f i <;> cases t : f j <;> rw [g] at x <;> rw [t] at y
  · exact False.elim (h (g.trans t.symm))
  · exact Nat.add_le_add x y
  · exact Nat.add_le_add y x
  exact False.elim (h (g.trans t.symm))

def paid (x y : A) (k : Nat) (S : V (stage k) → Prop) [DecidablePred S] :=
  pay (deck x y) (both k S)

theorem paidBound (x y : A) (a : Maximum S m) : paid x y k S ≤ 22*m := by
  have v := payLe (deck x y) (fun f => Nat.add_le_add (scoreBound a f false) (scoreBound a f true))
  rw [payConst,Nat.mul_add,← Z.nat_add_mul] at v
  exact v

end SedenionPG32.CD.Ratio
