import SedenionPG32.CDFanoBound

/- Count the terminal regions offering only one imaginary coordinate.
   An internal generator counts here only when no child is active. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive

variable {k m n : Nat}

def singles : (k : Nat) → (S : V (stage k) → Prop) → [DecidablePred S] → Nat
  | 0, S, _ => if Many S then 0 else GL.bit (Active S)
  | k+1, S, _ =>
    if Active (left S) ∨ Active (right S) then
      singles k (left S) + singles k (right S)
    else GL.bit (Active S)

theorem countOne (S : V (stage k) → Prop) [DecidablePred S] :
    11*GL.bit (Active S) ≤ votes k S + 4*GL.bit (Active S) := by
  have l := totalLe (fun u => oneBoth S (form u))
  rw [constTotal] at l
  have h : 11 * GL.bit (Active S) = 7 * GL.bit (Active S) + 4 * GL.bit (Active S) :=
    Z.nat_add_mul 7 4 _
  exact Nat.le_trans (Nat.le_of_eq h) (Nat.add_le_add_right l _)

theorem average (k : Nat) (S : V (stage k) → Prop) [DecidablePred S] :
    11 * width k S ≤ votes k S + 4 * singles k S := by
  induction k with
  | zero =>
    rw [singles]
    by_cases a : Many S
    · rw [ite_eq_left a]
      obtain ⟨i,j,p,x,y⟩ := a
      have t : Active S := ⟨i,p,x⟩
      have b : width 0 S = 1 := ite_eq_left t
      rw [b]
      exact pairVotes S ⟨i,j,p,x,y⟩
    rw [ite_eq_right a]
    exact countOne S
  | succ k ih =>
    rw [width,singles]
    by_cases a : Active (left S) ∨ Active (right S)
    · rw [ite_eq_left a,ite_eq_left a,Nat.mul_add,Nat.mul_add]
      have l : votes k (left S) + votes k (right S) ≤ votes (k+1) S := by
        have p := totalLe (fun u => down S (form u))
        rw [totalAdd] at p; exact p
      have x := Nat.add_le_add (ih (left S)) (ih (right S))
      rw [Nat.add_add_add_comm] at x
      exact Nat.le_trans x (Nat.add_le_add_right l _)
    rw [ite_eq_right a,ite_eq_right a]
    exact countOne S

theorem voteBound {S : V (stage k) → Prop} [DecidablePred S] (a : Maximum S m) :
    votes k S ≤ 14*m := by
  have x := totalLe (fun u => Nat.add_le_add (scoreBound a (form u) false)
    (scoreBound a (form u) true))
  rw [constTotal,Nat.mul_add,← Z.nat_add_mul] at x
  exact x

theorem charge {S : V (stage k) → Prop} [DecidablePred S]
    (t : Minimum S n) (a : Maximum S m) :
    11*n ≤ 14*m + 4*singles k S :=
  Nat.le_trans (Nat.mul_le_mul_left 11 (t.2 _ (treeCover k S)))
    (Nat.le_trans (average k S) (Nat.add_le_add_right (voteBound a) _))

theorem limit {w s m : Nat} (p : 11*w ≤ 14*m + 4*s) (e : 8*s ≤ w) :
    3*w ≤ 4*m := by
  have q := Nat.mul_le_mul_left 2 p
  rw [Nat.mul_add,← Z.nat_mul_assoc,← Z.nat_mul_assoc,← Z.nat_mul_assoc] at q
  have l : (21+1)*w ≤ 28*m + w := Nat.le_trans q (Nat.add_le_add_left e _)
  rw [Z.nat_add_mul,Nat.one_mul,Nat.add_comm (21*w),Nat.add_comm (28*m)] at l
  have d : (7*3)*w ≤ (7*4)*m := cutLeft l
  rw [Z.nat_mul_assoc,Z.nat_mul_assoc] at d
  exact Nat.le_of_mul_le_mul_left d (by decide)

theorem threshold {S : V (stage k) → Prop} [DecidablePred S]
    (t : Minimum S n) (a : Maximum S m) (e : 8*singles k S ≤ width k S) :
    3*n ≤ 4*m :=
  Nat.le_trans (Nat.mul_le_mul_left 3 (t.2 _ (treeCover k S)))
    (limit (Nat.le_trans (average k S) (Nat.add_le_add_right (voteBound a) _)) e)

theorem twice {S : V (stage k) → Prop} [DecidablePred S]
    (t : Minimum S n) (a : Maximum S m) : n ≤ 2*m := by
  let f : A → Bool := fun _ => false
  rw [Nat.two_mul]
  exact Nat.le_trans (t.2 _ (treeCover k S)) (Nat.le_trans (partition k S f)
    (Nat.add_le_add (scoreBound a f false) (scoreBound a f true)))

end SedenionPG32.CD.Ratio
