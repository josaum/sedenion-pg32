import SedenionPG32.CDQ
namespace SedenionPG32.CD.Q
open Z
variable {x y z u : Q} {b r k : Nat}

theorem Bound.neg (h : Bound b x) : Bound b (-x) := by
  change (-x.a).natAbs ≤ b*x.d
  rw [Int.natAbs_neg]; exact h

theorem Bound.add (h : Bound b x) (g : Bound r y) : Bound (b+r) (x+y) := by
  obtain ⟨d,a,c,p,v,w⟩ := common x y
  apply ((v.add w).bound p).mpr
  rw [nat_add_mul]
  exact Nat.le_trans (abs_sum _ _) (Nat.add_le_add ((v.bound p).mp h) ((w.bound p).mp g))

theorem mul4 (a b c d : Nat) : a*b*(c*d) = a*c*(b*d) := by
  rw [← nat_mul_assoc,nat_swap a b c,nat_mul_assoc]

theorem Bound.mul (h : Bound b x) (g : Bound r y) : Bound (b*r) (x*y) := by
  change (x.a*y.a).natAbs ≤ b*r*(x.d*y.d)
  rw [abs_prod,mul4]
  exact Nat.mul_le_mul h g

theorem Near.neg (h : Near k x y) : Near k (-x) (-y) := by
  obtain ⟨d,a,c,p,v,w⟩ := common x y
  apply (close p v.neg w.neg).mpr
  rw [← Z.neg_add,Int.natAbs_neg]
  exact (close p v w).mp h

theorem Near.shift (h : Near k x y) (z : Q) : Near k (x+z) (y+z) := by
  obtain ⟨d,a,c,f,p,v,w,t⟩ := triple x y z
  apply (close p (v.add t) (w.add t)).mpr
  rw [sub_shift]; exact (close p v w).mp h

theorem Near.shiftL (h : Near k x y) (z : Q) : Near k (z+x) (z+y) := by
  obtain ⟨d,a,c,f,p,v,w,t⟩ := triple x y z
  apply (close p (t.add v) (t.add w)).mpr
  rw [add_comm f,add_comm f,sub_shift]; exact (close p v w).mp h

theorem Near.add (h : Near (k+k) x y) (g : Near (k+k) z u) : Near k (x+z) (y+u) :=
  triangle (h.shift z) (g.shiftL y)

theorem scale_est {a c f : Int} {d : Nat} (h : (a + -c).natAbs*(k*b) ≤ d)
    (g : f.natAbs ≤ b*d) : (a*f + -(c*f)).natAbs*k ≤ d*d := by
  rw [← neg_mul,← add_mul,abs_prod,nat_swap]
  have e := Nat.mul_le_mul_left ((a + -c).natAbs*k) g
  rw [← nat_mul_assoc,nat_mul_assoc _ k b] at e
  exact Nat.le_trans e (Nat.mul_le_mul_right d h)

theorem Near.scale (h : Near (k*b) x y) (g : Bound b z) : Near k (x*z) (y*z) := by
  obtain ⟨d,a,c,f,p,v,w,t⟩ := triple x y z
  exact (close (Nat.mul_pos p p) (v.mul t) (w.mul t)).mpr
    (scale_est ((close p v w).mp h) ((t.bound p).mp g))

theorem Near.scaleL (h : Near (k*b) x y) (g : Bound b z) : Near k (z*x) (z*y) := by
  obtain ⟨d,a,c,f,p,v,w,t⟩ := triple x y z
  apply (close (Nat.mul_pos p p) (t.mul v) (t.mul w)).mpr
  rw [mul_comm f,mul_comm f]
  exact scale_est ((close p v w).mp h) ((t.bound p).mp g)

theorem product_near (h : Near ((k+k)*r) x y) (g : Near ((k+k)*b) z u)
    (a : Bound r z) (c : Bound b y) : Near k (x*z) (y*u) :=
  triangle (h.scale a) (g.scaleL c)

theorem small_neg (h : Small k x) : Small k (-x) := by
  change (-x.a).natAbs*k ≤ x.d; rw [Int.natAbs_neg]; exact h

theorem product_large (h : ¬Small k x) (g : ¬Small r y) : ¬Small (k*r) (x*y) := by
  have e := Nat.lt_of_not_le h
  have f := Nat.lt_of_not_le g
  have p := Nat.mul_lt_mul_of_pos_right e y.pos
  have q := Nat.mul_lt_mul_of_pos_left f (Nat.lt_trans x.pos e)
  intro s
  change (x.a*y.a).natAbs*(k*r) ≤ x.d*y.d at s
  rw [abs_prod,mul4] at s
  exact Nat.not_le_of_gt (Nat.lt_trans p q) s

theorem near_bound (h : Near 1 x y) (g : Bound b y) : Bound (1+b) x := by
  obtain ⟨d,a,c,p,v,w⟩ := common x y
  apply (v.bound p).mpr
  have e := (close p v w).mp h
  rw [Nat.mul_one] at e
  have t := abs_sum (a + -c) c
  rw [add_assoc,add_comm (-c),add_right_neg,add_zero] at t
  rw [nat_add_mul,Nat.one_mul]
  exact Nat.le_trans t (Nat.add_le_add e ((w.bound p).mp g))

theorem finite_bound (x : Q) : Bound x.a.natAbs x := by
  have e := Nat.mul_le_mul_left x.a.natAbs x.pos
  rw [Nat.mul_one] at e
  exact e

end SedenionPG32.CD.Q
