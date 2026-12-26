import SedenionPG32.CDSlices

/- Use the seven nonzero binary linear forms on the three low bits.
   The two shades count at least one and sometimes two at each leaf. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive Sparse.Action

variable {k m n : Nat} {l : Level}

theorem activeIff {S T : V l → Prop} (e : ∀ i, S i ↔ T i) : Active S ↔ Active T :=
  ⟨fun ⟨i,h,d⟩ => ⟨i,(e i).mp h,d⟩,fun ⟨i,h,d⟩ => ⟨i,(e i).mpr h,d⟩⟩

theorem bitEq {P Q : Prop} [Decidable P] [Decidable Q] (e : P ↔ Q) :
    GL.bit P = GL.bit Q := by
  unfold GL.bit
  by_cases a : P
  · rw [ite_eq_left a,ite_eq_left (e.mp a)]
  rw [ite_eq_right a,ite_eq_right (fun b => a (e.mpr b))]

theorem widthEq {S T : V (stage k) → Prop} [DecidablePred S] [DecidablePred T]
    (e : ∀ i, S i ↔ T i) : width k S = width k T := by
  induction k with
  | zero => exact bitEq (activeIff e)
  | succ k ih =>
    have a : ∀ i, left S i ↔ left T i := fun i => e (lo i)
    have b : ∀ i, right S i ↔ right T i := fun i => e (hi i)
    have h := or_congr (activeIff a) (activeIff b)
    conv => lhs; rw [width]
    conv => rhs; rw [width]
    by_cases d : Active (left S) ∨ Active (right S)
    · rw [ite_eq_left d,ite_eq_left (h.mp d),ih a,ih b]
    rw [ite_eq_right d,ite_eq_right (fun v => d (h.mpr v))]
    exact bitEq (activeIff e)

theorem dormant {S : V (stage k) → Prop} [DecidablePred S] (h : ¬Active S) :
    width k S = 0 := by
  cases k with
  | zero => exact ite_eq_right h
  | succ k =>
    have a : ¬(Active (left S) ∨ Active (right S)) := by
      rintro (⟨i,p,d⟩|⟨i,p,_⟩)
      · exact h ⟨lo i,p,lo_ne d⟩
      exact h ⟨hi i,p,hi_ne _⟩
    rw [width,ite_eq_right a]; exact ite_eq_right h

theorem branch (S : V (.next (stage k)) → Prop) [DecidablePred S] :
    width k (left S) + width k (right S) ≤ width (k+1) S := by
  by_cases a : Active (left S) ∨ Active (right S)
  · conv => rhs; rw [width,ite_eq_left a]
    exact Nat.le_refl _
  rw [dormant (S:=left S) (fun x => a (.inl x)),
      dormant (S:=right S) (fun x => a (.inr x))]
  exact Nat.zero_le _

def both (k : Nat) (S : V (stage k) → Prop) [DecidablePred S] (f : A → Bool) :=
  score k S f false + score k S f true

theorem down (S : V (.next (stage k)) → Prop) [DecidablePred S] (f : A → Bool) :
    both k (left S) f + both k (right S) f ≤ both (k+1) S f := by
  have r (b : Bool) : score k (left S) f b + score k (right S) f (!b)
      ≤ score (k+1) S f b := by
    have e : ∀ i, shade k (right S) f (!b) i ↔ right (shade (k+1) S f b) i := by
      intro i
      change (S (hi i) ∧ paint f k i = !b) ↔ (S (hi i) ∧ (!(paint f k i)) = b)
      exact and_congr_right (fun _ => by cases paint f k i <;> cases b <;> decide)
    unfold score
    rw [widthEq e]; exact branch (shade (k+1) S f b)
  unfold both
  rw [Nat.add_comm (score k (right S) f false),Nat.add_add_add_comm]
  exact Nat.add_le_add (r false) (r true)

theorem oneHit {S : V (stage k) → Prop} [DecidablePred S] {i} (h : S i) (d : i ≠ z)
    (f : A → Bool) : 1 ≤ score k S f (paint f k i) :=
  widthPos (S:=shade k S f (paint f k i)) ⟨i,⟨h,rfl⟩,d⟩

theorem oneBoth (S : V (stage k) → Prop) [DecidablePred S] (f : A → Bool) :
    GL.bit (Active S) ≤ both k S f := by
  by_cases t : Active S
  · unfold GL.bit; rw [ite_eq_left t]
    obtain ⟨i,h,d⟩ := t
    have p := oneHit h d f
    unfold both
    cases e : paint f k i with
    | false => rw [e] at p; exact Nat.le_trans p (Nat.le_add_right _ _)
    | true => rw [e] at p; exact Nat.le_trans p (Nat.le_add_left _ _)
  unfold GL.bit; rw [ite_eq_right t]; exact Nat.zero_le _

theorem partition (k : Nat) (S : V (stage k) → Prop) [DecidablePred S] (f : A → Bool) :
    width k S ≤ both k S f := by
  induction k with
  | zero => exact oneBoth S f
  | succ k ih =>
    rw [width]
    by_cases a : Active (left S) ∨ Active (right S)
    · rw [ite_eq_left a]
      exact Nat.le_trans (Nat.add_le_add (ih (left S)) (ih (right S))) (down S f)
    rw [ite_eq_right a]
    exact oneBoth S f

def form (u i : A) : Bool :=
  let mask := tableAt [0,170,204,102,240,90,60,150] (index u) 0
  (mask >>> index i) % 2 == 1

def total (f : A → Nat) := vSum (fun u => if u = z then 0 else f u)

theorem totalLe {f g : A → Nat} (h : ∀ u, f u ≤ g u) : total f ≤ total g := by
  apply sumLe
  intro u
  by_cases a : u = z
  · rw [ite_eq_left a,ite_eq_left a]; exact Nat.le_refl _
  rw [ite_eq_right a,ite_eq_right a]; exact h _

theorem totalAdd (f g : A → Nat) : total (fun i => f i + g i) = total f + total g := by
  unfold total
  rw [← sum_add]
  apply sum_eq
  intro i
  by_cases t : i = z
  · rw [ite_eq_left t,ite_eq_left t,ite_eq_left t]
  rw [ite_eq_right t,ite_eq_right t,ite_eq_right t]

theorem constTotal (a : Nat) : total (fun _ => a) = 7*a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change total (fun _ => a+1) = _
    rw [totalAdd (fun _ => a) (fun _ => 1),ih,Nat.mul_succ]
    rfl

def gain (i j u : A) := if form u i = form u j then 1 else 2

theorem separates : ∀ i j : A, i ≠ j → total (gain i j) = 11 := by
  decide +kernel

def Many (S : V l → Prop) := ∃ i j, S i ∧ i ≠ z ∧ S j ∧ j ≠ z ∧ i ≠ j

instance manyDec (S : V l → Prop) [DecidablePred S] : Decidable (Many S) := by
  unfold Many; infer_instance

def votes (k : Nat) (S : V (stage k) → Prop) [DecidablePred S] :=
  total (fun u => both k S (form u))

theorem pairVotes (S : A → Prop) [DecidablePred S] (r : Many S) : 11 ≤ votes 0 S := by
  obtain ⟨i,j,a,b,c,d,e⟩ := r
  rw [← separates i j e]
  apply totalLe
  intro u
  unfold gain
  by_cases h : form u i = form u j
  · rw [ite_eq_left h]
    have g := oneBoth S (form u)
    have act : Active S := ⟨i,a,b⟩
    unfold GL.bit at g; rw [ite_eq_left act] at g; exact g
  rw [ite_eq_right h]
  have x : 1 ≤ score 0 S (form u) (form u i) := oneHit a b _
  have y : 1 ≤ score 0 S (form u) (form u j) := oneHit c d _
  unfold both
  cases g : form u i <;> cases t : form u j <;> rw [g] at x <;> rw [t] at y
  · exact False.elim (h (g.trans t.symm))
  · exact Nat.add_le_add x y
  · exact Nat.add_le_add y x
  exact False.elim (h (g.trans t.symm))

end SedenionPG32.CD.Ratio
