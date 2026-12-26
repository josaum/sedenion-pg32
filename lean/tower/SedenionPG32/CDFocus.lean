import SedenionPG32.CDDeck

/- Choose the distinguished pair from one doubly occupied leaf. The same
   eleven tests must be used globally, across all prefixes. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive Passes

variable {k n m : Nat} {S : V (stage k) → Prop} [DecidablePred S]

variable {x y : A}

theorem payOne (S : V (stage k) → Prop) [DecidablePred S] (x y : A) :
    17*GL.bit (Active S) ≤ paid x y k S + 6*GL.bit (Active S) := by
  have l := payLe (deck x y) (oneBoth S)
  rw [payConst] at l
  exact Nat.le_trans (Nat.le_of_eq (Z.nat_add_mul 11 6 _)) (Nat.add_le_add_right l _)

theorem deckStep (S : V (stage (k+1)) → Prop) [DecidablePred S] (x y : A)
    (d : Active (left S) ∨ Active (right S)) {u v : Nat}
    (a : 17*width k (left S) + u ≤ paid x y k (left S) + 6*singles k (left S))
    (b : 17*width k (right S) + v ≤ paid x y k (right S) + 6*singles k (right S)) :
    17*width (k+1) S + (u+v) ≤ paid x y (k+1) S + 6*singles (k+1) S := by
  have e := payLe (deck x y) (down S)
  rw [payAdd] at e
  have g := Nat.add_le_add a b
  rw [Nat.add_add_add_comm,Nat.add_add_add_comm (paid _ _ _ _)] at g
  rw [width,singles,ite_eq_left d,ite_eq_left d,Nat.mul_add,Nat.mul_add]
  exact Nat.le_trans g (Nat.add_le_add_right e _)

theorem payBase (r : ActualPair x y) (k : Nat) (S : V (stage k) → Prop) [DecidablePred S] :
    17*width k S ≤ paid x y k S + 6*singles k S := by
  induction k with
  | zero =>
    rw [singles]
    by_cases t : Many S
    · rw [ite_eq_left t]
      obtain ⟨i,j,a,b,c,d,e⟩ := t
      have act : Active S := ⟨i,a,b⟩
      rw [show width 0 S = 1 from ite_eq_left act]
      exact Nat.le_trans (separated17 x y i j r ⟨b,d,e⟩)
        (payLe (deck x y) (rewardBound S a b c d))
    rw [ite_eq_right t]; exact payOne S x y
  | succ k ih =>
    by_cases d : Active (left S) ∨ Active (right S)
    · exact deckStep S x y d (u:=0) (v:=0) (ih _) (ih _)
    rw [width,singles,ite_eq_right d,ite_eq_right d]
    exact payOne S x y

theorem focus (h : TwoRows k S) (w : width k S < setSize S) :
    ∃ x y, ActualPair x y ∧ 17*width k S + 4 ≤ paid x y k S + 6*singles k S := by
  induction k with
  | zero =>
    have t : Many S := by
      apply Decidable.byContradiction
      intro g
      have l := twoRowsSize h
      rw [singles,ite_eq_right g, Nat.two_mul] at l
      rw [Nat.add_comm] at l
      exact Nat.not_le_of_gt w (cutLeft l)
    obtain ⟨x,y,a,b,c,d,e⟩ := t
    have act : Active S := ⟨x,a,b⟩
    refine ⟨x,y,⟨b,d,e⟩,?_⟩
    rw [show width 0 S = 1 from ite_eq_left act]
    have l := payLe (deck x y) (rewardBound S a b c d)
    rw [separated21 x y ⟨b,d,e⟩] at l
    exact Nat.le_trans l (Nat.le_add_right _ _)
  | succ k ih =>
    have d : Active (left S) ∨ Active (right S) := by
      apply Decidable.byContradiction
      intro g
      have l := twoRowsSize h
      rw [singles,width,ite_eq_right g,ite_eq_right g,Nat.two_mul,Nat.add_comm] at l
      rw [width,ite_eq_right g] at w
      exact Nat.not_le_of_gt w (cutLeft l)
    rw [TwoRows] at h
    by_cases a : width k (left S) < setSize (left S)
    · obtain ⟨x,y,g,p⟩ := ih h.1 a
      exact ⟨x,y,g,deckStep S x y d (u:=4) (v:=0) p (payBase g k _)⟩
    have b : width k (right S) < setSize (right S) := by
      apply Nat.lt_of_not_le
      intro v
      exact Nat.not_le_of_gt w (Nat.le_trans (Nat.add_le_add (Nat.le_of_not_lt a) v)
        (branch (k:=k) S))
    obtain ⟨x,y,g,p⟩ := ih h.2 b
    exact ⟨x,y,g,deckStep S x y d (u:=0) (v:=4) (payBase g k _) p⟩

end SedenionPG32.CD.Ratio
