import SedenionPG32.CDTwoRows

/- Hereditary density in the critical pieces. Only a lower bound for the
   fourteen candidate packings is needed, even at arbitrarily high stages. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive Passes

variable {k n m : Nat} {S : V (stage k) → Prop} [DecidablePred S]

theorem twoRowsVotes (h : TwoRows k S) : 11*setSize S + 3*singles k S ≤ 2*votes k S := by
  have r := Nat.mul_le_mul_left 11 (twoRowsSize h)
  have q := Nat.mul_le_mul_left 2 (average k S)
  rw [Nat.mul_add,← Z.nat_mul_assoc] at r
  rw [Nat.mul_add,← Z.nat_mul_assoc,← Z.nat_mul_assoc] at q
  have a : 11*setSize S + (3+8)*singles k S ≤ 2*votes k S + 8*singles k S :=
    Nat.le_trans r q
  rw [Z.nat_add_mul,← Nat.add_assoc,Nat.add_comm _ (8*singles k S),
    Nat.add_comm (2*votes k S)] at a
  exact cutLeft a

theorem twoRowsDensity (h : TwoRows k S) (a : Maximum S m) :
    11*setSize S + 3*singles k S ≤ 28*m :=
  Nat.le_trans (twoRowsVotes h)
    (Nat.le_trans (Nat.mul_le_mul_left 2 (voteBound a)) (Nat.le_of_eq (Z.nat_mul_assoc 2 14 m).symm))

/-- Any violating critical piece would need a deficit of at least three
    units even after replacing the actual maximum by the Fano votes. -/
theorem coreDeficit (h : Core S) (a : Maximum S m) (f : 4*m < 3*cost S) :
    2*votes k S + cost S ≤ 11*setSize S + 4 := by
  have l := Nat.mul_le_mul_left 11 h.2.2
  rw [Nat.mul_succ,← Z.nat_mul_assoc] at l
  have r : 7*(4*m+1) ≤ 7*(3*cost S) := Nat.mul_le_mul_left 7 f
  rw [Nat.mul_succ,← Z.nat_mul_assoc,← Z.nat_mul_assoc] at r
  have u := Nat.mul_le_mul_left 2 (voteBound a)
  rw [← Z.nat_mul_assoc] at u
  have q : 2*votes k S + 7 + cost S ≤ 11*setSize S + 4 + 7 := by
    have e : 21*cost S + cost S = 22*cost S := (Nat.succ_mul 21 (cost S)).symm
    have b := Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add_right u 7) r) (cost S)
    exact Nat.le_trans b (Nat.le_trans (Nat.le_of_eq e) l)
  rw [Nat.add_right_comm _ 7,Nat.add_comm _ 7,Nat.add_comm (11*setSize S+4)] at q
  exact cutLeft q

/-- A sufficient condition tested only on critical induced pieces. -/
theorem denseCore (h : Core S) (d : 11*setSize S ≤ 2*votes k S + 2) :
    Bound 3 4 S := by
  obtain ⟨m,a⟩ := peak (S:=S) (p:=cost S) (fun _ v => weak v (leastCost S).1)
  refine ⟨m,a.1,Nat.le_of_not_lt ?_⟩
  intro f
  have g := (risk (leastCost S) a f).2.2.1
  have v := Nat.le_trans (coreDeficit h a f) (Nat.add_le_add_right d 4)
  have six : cost S ≤ 6 := cutLeft (x:=2*votes k S) v
  exact Nat.not_le_of_gt g six

theorem byVotes (p : Plain S) (b : TriangleFree S)
    (d : ∀ (T : V (stage k) → Prop) [DecidablePred T], (∀ i, T i → S i) →
      Core T → 11*setSize T ≤ 2*votes k T + 2)
    (t : Minimum S n) (a : Maximum S m) : 3*n ≤ 4*m :=
  coreBound p b (fun T _ e h => denseCore h (d T e h)) t a

theorem twoRowsRatio (h : TwoRows k S) (t : Minimum S n) (a : Maximum S m) :
    3*n ≤ 4*m := by
  apply byVotes (twoRowsPlain h) (twoRowsGraph h) _ t a
  intro T _ e _
  exact Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (twoRowsVotes (twoRowsSub h e)) (Nat.le_add_right _ _))

end SedenionPG32.CD.Ratio
