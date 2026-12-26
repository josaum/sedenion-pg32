import SedenionPG32.CDFocus

/- A critical obstruction above 13/10 can only have seven vertices.
   Integer rounding is used before passing to induced subgraphs. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive Passes

variable {k n m : Nat} {S : V (stage k) → Prop} [DecidablePred S]

theorem sharpCount (h : TwoRows k S) (a : Maximum S m) (d : width k S < setSize S) :
    17*setSize S + 5*singles k S + 8 ≤ 44*m := by
  obtain ⟨x,y,_,v⟩ := focus h d
  have r := Nat.mul_le_mul_left 17 (twoRowsSize h)
  have q := Nat.mul_le_mul_left 2 (Nat.le_trans v (Nat.add_le_add_right (paidBound x y a) _))
  rw [Nat.mul_add,← Z.nat_mul_assoc] at r
  rw [Nat.mul_add,Nat.mul_add,← Z.nat_mul_assoc,← Z.nat_mul_assoc,← Z.nat_mul_assoc] at q
  have p : 17*setSize S + (5+12)*singles k S + 8 ≤ 44*m + 12*singles k S :=
    Nat.le_trans (Nat.add_le_add_right r 8) q
  rw [Z.nat_add_mul,← Nat.add_assoc,Nat.add_right_comm _ (12*singles k S),
    Nat.add_comm _ (12*singles k S),Nat.add_comm (44*m)] at p
  exact cutLeft p

theorem narrowCost (h : TwoRows k S) (c : Core S) (a : Maximum S m) :
    34*cost S ≤ 44*m + 4 := by
  by_cases s : singles k S = 0
  · have g := charge (leastCost S) a
    rw [s,Nat.mul_zero,Nat.add_zero] at g
    have l := Nat.mul_le_mul_left 34 g
    rw [← Z.nat_mul_assoc,← Z.nat_mul_assoc] at l
    have u : (11*34)*cost S ≤ (11*44)*m :=
      Nat.le_trans l (Nat.mul_le_mul_right m (by decide))
    rw [Z.nat_mul_assoc,Z.nat_mul_assoc] at u
    exact Nat.le_trans (Nat.le_of_mul_le_mul_left u (by decide)) (Nat.le_add_right _ _)
  by_cases d : width k S < setSize S
  · have p := sharpCount h a d
    have g := Nat.mul_le_mul_left 17 c.2.2
    rw [Nat.mul_succ,← Z.nat_mul_assoc] at g
    have v := Nat.mul_le_mul_left 5 (Nat.pos_of_ne_zero s)
    have t : 17*setSize S + 13 ≤ 44*m := Nat.le_trans
      (Nat.add_le_add_right (Nat.add_le_add_left v (17*setSize S)) 8) p
    exact Nat.le_trans g (Nat.add_le_add_right t 4)
  let f : A → Bool := fun _ => false
  have w : width k S ≤ 2*m := by
    rw [Nat.two_mul]
    exact Nat.le_trans (partition k S f)
      (Nat.add_le_add (scoreBound a f false) (scoreBound a f true))
  have r := Nat.le_trans c.2.2 (Nat.succ_le_succ (Nat.le_trans (Nat.le_of_not_lt d) w))
  have q : cost S ≤ m := by
    apply Nat.le_of_not_lt
    intro y
    have p : 2*(m+1) ≤ 2*m+1 := Nat.le_trans (Nat.mul_le_mul_left 2 y) r
    rw [Nat.mul_succ] at p
    exact Nat.not_succ_le_self 1 (cutLeft p)
  exact Nat.le_trans (Nat.mul_le_mul (by decide : 34 ≤ 44) q) (Nat.le_add_right _ _)

theorem smallPeak {c : Nat} (d : 34*c ≤ 44*m+4) (f : 13*m < 10*c) : m ≤ 3 := by
  have g : 34*(13*m+1) ≤ 34*(10*c) := Nat.mul_le_mul_left 34 f
  have r := Nat.mul_le_mul_left 10 d
  rw [Nat.mul_succ,← Z.nat_mul_assoc,← Z.nat_mul_assoc] at g
  rw [Nat.mul_add,← Z.nat_mul_assoc,← Z.nat_mul_assoc] at r
  have t : (440+2)*m+34 ≤ 440*m+40 := Nat.le_trans g r
  rw [Z.nat_add_mul,Nat.add_assoc] at t
  have v : 2*m + 34 ≤ 6 + 34 := cutLeft t
  rw [Nat.add_comm,Nat.add_comm 6] at v
  exact Nat.le_of_mul_le_mul_left (cutLeft v : 2*m ≤ 2*3) (by decide)

theorem smallValues : ∀ c : Fin 5, ∀ a : Fin 4,
    3*c.val ≤ 4*a.val → 13*a.val < 10*c.val → a.val = 3 ∧ c.val = 4 := by decide +kernel

theorem narrowCore (h : TwoRows k S) (c : Core S) (a : Maximum S m) (f : 13*m < 10*cost S) :
    m = 3 ∧ cost S = 4 ∧ setSize S = 7 := by
  have d := smallPeak (narrowCost h c a) f
  have g := twoRowsRatio h (leastCost S) a
  have u : 3*cost S ≤ 3*4 := Nat.le_trans g (Nat.mul_le_mul_left 4 d)
  have v : cost S ≤ 4 := Nat.le_of_mul_le_mul_left u (by decide)
  obtain ⟨r,t⟩ := smallValues ⟨cost S,Nat.lt_succ_of_le v⟩ ⟨m,Nat.lt_succ_of_le d⟩ g f
  change m = 3 at r
  change cost S = 4 at t
  refine ⟨r,t,Nat.le_antisymm ?_ ?_⟩
  · have q := twoRowsDensity h a
    rw [r] at q
    apply Nat.le_of_not_lt
    intro e
    have l : 11*8 ≤ 28*3 := Nat.le_trans (Nat.mul_le_mul_left 11 e)
      (Nat.le_trans (Nat.le_add_right _ _) q)
    exact (by decide : ¬11*8 ≤ 28*3) l
  have q := c.2.2
  rw [t] at q
  exact Nat.le_of_succ_le_succ q

end SedenionPG32.CD.Ratio
