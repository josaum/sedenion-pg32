import SedenionPG32.CDAdditive

/- One extra parity bit separates copies for every number of replications.
   This works for any support and any pair of integral slope coefficients. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive
variable {k a b c d n m : Nat} {l : Level}

theorem stackOpt {P Q : V (stage k) → Prop} [DecidablePred P] [DecidablePred Q]
    (e : Disjoint P Q) (x : Minimum P a ∧ Maximum P b) (y : Minimum Q c ∧ Maximum Q d) :
    Minimum (stack P Q) (a+c) ∧ Maximum (stack P Q) (b+d) :=
  ⟨stackMin e x.1 y.1,stackMax e x.2 y.2⟩

theorem stackApart {P Q : V l → Prop} (p : Disjoint P Q) :
    Disjoint (stack P Q) (stack Q P) := by
  intro i
  cases i with
  | lo i => exact fun _ a b => p i a.2 a.1 b.1
  | hi i => exact fun _ a b => p i a.2 b.1 a.1

theorem nilOpt (l : Level) :
    Minimum (fun _ : V l => False) 0 ∧ Maximum (fun _ : V l => False) 0 := by
  have h : Covered (fun _ : V l => False) 0 :=
    ⟨Fin 0,finSize _,fun _ _ => False,fun i => False.elim (Nat.not_lt_zero _ i.isLt),
      fun _ t => False.elim t⟩
  exact ⟨⟨h,fun _ _ => Nat.zero_le _⟩,vac _,fun _ p => weak p h⟩

def repeatSet (S : V (stage k) → Prop) :
    (r : Nat) → Bool → V (stage (k+1+r)) → Prop
  | 0, false => stack S (fun _ => False)
  | 0, true => stack (fun _ => False) S
  | r+1, b => stack (repeatSet S r b) (repeatSet S r (!b))

instance repeatDec (S : V (stage k) → Prop) [DecidablePred S] :
    (r : Nat) → (b : Bool) → DecidablePred (repeatSet S r b)
  | 0, false => stackDec S (fun _ => False)
  | 0, true => stackDec (fun _ => False) S
  | r+1, b => @stackDec _ _ _ (repeatDec S r b) (repeatDec S r (!b))

theorem repeatApart (S : V (stage k) → Prop) (r : Nat) (b : Bool) :
    Disjoint (repeatSet S r b) (repeatSet S r (!b)) := by
  induction r generalizing b with
  | zero =>
    cases b
    · exact stackApart (fun _ _ _ f => f)
    exact stackApart (fun _ _ f _ => f)
  | succ r ih =>
    change Disjoint (stack (repeatSet S r b) (repeatSet S r (!b)))
      (stack (repeatSet S r (!b)) (repeatSet S r (!(!b))))
    rw [Bool.not_not]; exact stackApart (ih b)

theorem amplify {S : V (stage k) → Prop} [DecidablePred S]
    (t : Minimum S n) (u : Maximum S m) (r : Nat) (b : Bool) :
    Minimum (repeatSet S r b) (n*2^r) ∧ Maximum (repeatSet S r b) (m*2^r) := by
  induction r generalizing b with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one,Nat.mul_one]
    cases b
    · exact stackOpt (P:=S) (Q:=fun _ => False) (fun _ _ _ v => v) ⟨t,u⟩ (nilOpt _)
    have e := stackOpt (P:=fun _ => False) (Q:=S) (fun _ _ v _ => v) (nilOpt _) ⟨t,u⟩
    rw [Nat.zero_add,Nat.zero_add] at e; exact e
  | succ r ih =>
    rw [dbl,Nat.mul_add,Nat.mul_add]
    exact stackOpt (k:=k+1+r) (repeatApart S r b) (ih b) (ih (!b))

def Line (a b : Nat) := ∀ (k : Nat) (S : V (stage k) → Prop) [DecidablePred S]
  (n m : Nat), Minimum S n → Maximum S m → a*n ≤ b*m

def Additive (a b : Nat) := ∃ C : Nat, ∀ (k : Nat) (S : V (stage k) → Prop)
  [DecidablePred S] (n m : Nat), Minimum S n → Maximum S m → a*n ≤ b*m + C

/-- Uniform little-o of the dimension, tested at dyadic precisions. -/
def Sublinear (a b : Nat) := ∀ c : Nat, ∃ N : Nat, ∀ k, N ≤ k →
  ∀ (S : V (stage k) → Prop) [DecidablePred S] (n m : Nat),
    Minimum S n → Maximum S m → 2^c * (a*n) ≤ 2^c * (b*m) + 2^(k+3)

theorem excess {S : V (stage k) → Prop} [DecidablePred S] (t : Minimum S n)
    (u : Maximum S m) (fail : b*m < a*n) (r : Nat) :
    ∃ (D : V (stage (k+1+r)) → Prop) (_ : DecidablePred D) (x y : Nat),
      Minimum D x ∧ Maximum D y ∧ b*y + 2^r ≤ a*x := by
  have h := amplify t u r false
  refine ⟨_,repeatDec S r false,_,_,h.1,h.2,?_⟩
  rw [← Z.nat_mul_assoc,← Z.nat_mul_assoc,← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ fail

theorem removeConstant : Additive a b ↔ Line a b := by
  constructor
  · rintro ⟨C,h⟩ k S d n m t u
    apply Nat.le_of_not_lt
    intro f
    obtain ⟨D,e,x,y,w,g,r⟩ := excess t u f C
    exact Nat.not_le_of_gt Nat.lt_two_pow_self (cutLeft (Nat.le_trans r (h _ D x y w g)))
  exact fun h => ⟨0,fun k S _ n m => h k S n m⟩

theorem powerSum (x y : Nat) : 2^(x+y) = 2^x * 2^y := by
  induction y with
  | zero => exact (Nat.mul_one _).symm
  | succ y ih => rw [Nat.add_succ,dbl,dbl y,Nat.mul_add,ih]

theorem removeError : Sublinear a b ↔ Line a b := by
  constructor
  · intro h k S d n m t u
    apply Nat.le_of_not_lt
    intro f
    obtain ⟨N,w⟩ := h (k+1+3+1)
    obtain ⟨D,e,x,y,p,q,r⟩ := excess t u f N
    have v := w _ (Nat.le_add_left N (k+1)) D x y p q
    have j := Nat.le_trans (Nat.mul_le_mul_left (2^(k+1+3+1)) r) v
    rw [Nat.mul_add] at j
    have g := cutLeft j
    rw [← powerSum,Nat.add_right_comm (k+1+3) 1 N,Nat.add_right_comm (k+1) 3 N] at g
    rw [dbl] at g
    exact Nat.not_le_of_gt (Nat.lt_add_of_pos_right (Nat.two_pow_pos _)) g
  intro h c
  exact ⟨0,fun k _ S _ n m t u =>
    Nat.le_trans (Nat.mul_le_mul_left _ (h k S n m t u)) (Nat.le_add_right _ _)⟩

end SedenionPG32.CD.Ratio
