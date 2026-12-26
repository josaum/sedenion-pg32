import SedenionPG32.CDZ

namespace SedenionPG32.CD
namespace Z

theorem abs_prod (a b : Int) : (a*b).natAbs = a.natAbs*b.natAbs := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => rfl
    | negSucc n =>
      change (Int.ofNat m * -Int.ofNat (n+1)).natAbs = m*(n+1)
      rw [mul_neg,Int.natAbs_neg]; rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      change (-Int.ofNat (m+1) * Int.ofNat n).natAbs = (m+1)*n
      rw [neg_mul,Int.natAbs_neg]; rfl
    | negSucc n => rfl

theorem abs_sub (m n : Nat) : (Int.subNatNat m n).natAbs ≤ m+n := by
  unfold Int.subNatNat
  cases e : n - m with
  | zero => exact Nat.le_trans (Nat.sub_le m n) (Nat.le_add_right _ _)
  | succ t =>
    change t+1 ≤ m+n
    rw [← e]; exact Nat.le_trans (Nat.sub_le n m) (Nat.le_add_left _ _)

theorem abs_sum (a b : Int) : (a+b).natAbs ≤ a.natAbs+b.natAbs := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact Nat.le_refl _
    | negSucc n => exact abs_sub m (n+1)
  | negSucc m =>
    cases b with
    | ofNat n => rw [add_comm,Nat.add_comm]; exact abs_sub n (m+1)
    | negSucc n =>
      change (Int.negOfNat (m+1) + Int.negOfNat (n+1)).natAbs ≤ (m+1)+(n+1)
      rw [negOfNat_add_negOfNat]; exact Nat.le_refl _

theorem sub_cancel (a b c : Int) : a + -b + (b + -c) = a + -c := by
  rw [add_assoc,← add_assoc (-b),add_comm (-b),add_right_neg,zero_add]

theorem sub_shift (a b c : Int) : (a+c) + -(b+c) = a + -b := by
  rw [add_comm b c, neg_add,add_assoc,← add_assoc c,add_right_neg,zero_add]

theorem sub_swap (a b : Int) : b + -a = -(a + -b) := by
  rw [neg_add,Int.neg_neg,add_comm]

theorem unscale {a b c : Nat} (h : a*c ≤ b*c) (p : 0 < c) : a ≤ b :=
  Nat.le_of_not_gt (fun t => Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right t p) h)

theorem nat_swap (a b c : Nat) : a*b*c = a*c*b := by
  rw [nat_mul_assoc,Nat.mul_comm b c,← nat_mul_assoc]
theorem swap (a b c : Int) : a*b*c = a*c*b := by
  rw [mul_assoc,mul_comm b c,← mul_assoc]
theorem interchange (a b c d : Int) : a*b*(c*d) = a*c*(b*d) := by
  rw [← mul_assoc,swap a b c,mul_assoc]

end Z

/-- A fraction. Denominators need not be reduced. -/
structure Q where
  a : Int
  d : Nat
  pos : 0 < d

namespace Q
open Z
def ofZ (x : Int) : Q := ⟨x,1,Nat.zero_lt_succ _⟩
instance instZero : Zero Q := ⟨ofZ 0⟩
instance instOfNat : OfNat Q 1 := ⟨ofZ 1⟩
instance instAdd : Add Q := ⟨fun x y =>
  ⟨x.a*Int.ofNat y.d + y.a*Int.ofNat x.d,x.d*y.d,Nat.mul_pos x.pos y.pos⟩⟩
instance instNeg : Neg Q := ⟨fun x => ⟨-x.a,x.d,x.pos⟩⟩
instance instMul : Mul Q := ⟨fun x y => ⟨x.a*y.a,x.d*y.d,Nat.mul_pos x.pos y.pos⟩⟩

/-- The value of x is a/d. Positivity is required at comparison sites. -/
def Rep (x : Q) (d : Nat) (a : Int) := x.a*Int.ofNat d = a*Int.ofNat x.d
def Bound (b : Nat) (x : Q) := x.a.natAbs ≤ b*x.d
def Small (k : Nat) (x : Q) := x.a.natAbs*k ≤ x.d
def Near (k : Nat) (x y : Q) := Small k (x + -y)
variable {x y z : Q} {d e b k j : Nat} {a c : Int}

theorem own (x : Q) : Rep x x.d x.a := rfl
theorem zero (d : Nat) : Rep 0 d 0 := by
  change 0*Int.ofNat d = (0 : Int)*1
  rw [Integer.zMul,Integer.zMul]
theorem of_int (a : Int) : Rep (ofZ a) 1 a := rfl

theorem Rep.neg (h : Rep x d a) : Rep (-x) d (-a) := by
  change -x.a*Int.ofNat d = -a*Int.ofNat x.d
  rw [neg_mul,neg_mul, h]

theorem Rep.scale (h : Rep x d a) (e : Nat) : Rep x (d*e) (a*Int.ofNat e) := by
  change x.a*(Int.ofNat d*Int.ofNat e) = a*Int.ofNat e*Int.ofNat x.d
  rw [← mul_assoc,h,Z.swap]

theorem Rep.add (h : Rep x d a) (p : Rep y d c) : Rep (x+y) d (a+c) := by
  change (x.a*Int.ofNat y.d + y.a*Int.ofNat x.d)*Int.ofNat d =
    (a+c)*(Int.ofNat x.d*Int.ofNat y.d)
  rw [add_mul,Z.swap x.a,Z.swap y.a,h,p,add_mul,mul_assoc,mul_assoc,mul_comm (Int.ofNat y.d)]

theorem Rep.mul (h : Rep x d a) (p : Rep y e c) : Rep (x*y) (d*e) (a*c) := by
  change x.a*y.a*(Int.ofNat d*Int.ofNat e) = a*c*(Int.ofNat x.d*Int.ofNat y.d)
  rw [interchange,h,p,interchange]

theorem common (x y : Q) : ∃ d a c, 0 < d ∧ Rep x d a ∧ Rep y d c := by
  refine ⟨_,_,y.a*Int.ofNat x.d,Nat.mul_pos x.pos y.pos,(own x).scale y.d,?_⟩
  rw [Nat.mul_comm]
  exact (own y).scale x.d

theorem triple (x y z : Q) : ∃ d a c f, 0 < d ∧ Rep x d a ∧ Rep y d c ∧ Rep z d f := by
  obtain ⟨d,a,c,p,h,g⟩ := common x y
  refine ⟨_,_,_,z.a*Int.ofNat d,Nat.mul_pos p z.pos,h.scale z.d,g.scale z.d,?_⟩
  rw [Nat.mul_comm]; exact (own z).scale d

theorem Rep.abs (h : Rep x d a) : x.a.natAbs*d = a.natAbs*x.d := by
  have u := congrArg Int.natAbs h
  rw [abs_prod,abs_prod] at u
  exact u

theorem Rep.bound (h : Rep x d a) (p : 0 < d) : Bound b x ↔ a.natAbs ≤ b*d := by
  constructor
  · intro e
    have u := Nat.mul_le_mul_right d e
    rw [h.abs,nat_swap b] at u
    exact Z.unscale u x.pos
  · intro e
    have u := Nat.mul_le_mul_right x.d e
    rw [← h.abs,nat_swap b] at u
    exact Z.unscale u p

theorem Rep.small (h : Rep x d a) (p : 0 < d) : Small k x ↔ a.natAbs*k ≤ d := by
  constructor
  · intro e
    have u := Nat.mul_le_mul_right d e
    rw [nat_swap,h.abs,nat_swap,Nat.mul_comm x.d] at u
    exact Z.unscale u x.pos
  · intro e
    have u := Nat.mul_le_mul_right x.d e
    rw [nat_swap,← h.abs,nat_swap,Nat.mul_comm d] at u
    exact Z.unscale u p

theorem close (p : 0 < d) (h : Rep x d a) (g : Rep y d c) :
    Near k x y ↔ (a + -c).natAbs*k ≤ d := (h.add g.neg).small p

theorem exact_near (p : 0 < d) (h : Rep x d a) (g : Rep y d a) (k : Nat) : Near k x y := by
  apply (close p h g).mpr
  rw [add_right_neg ,show Int.natAbs 0 = 0 by rfl,Nat.zero_mul]; exact Nat.zero_le _

theorem refl (k : Nat) (x : Q) : Near k x x := exact_near x.pos (own x) (own x) k

theorem near_zero (k : Nat) (x : Q) : Near k x 0 ↔ Small k x := by
  apply Iff.trans (close x.pos (own x) (zero _))
  rw [show -(0 : Int) = 0 by rfl,add_zero]; exact Iff.rfl

theorem Near.symm (h : Near k x y) : Near k y x := by
  obtain ⟨d,a,c,p,u,v⟩ := common x y
  apply (close p v u).mpr
  rw [sub_swap,Int.natAbs_neg]; exact (close p u v).mp h

theorem Near.weaken (h : Near k x y) (e : j ≤ k) : Near j x y :=
  Nat.le_trans (Nat.mul_le_mul_left _ e) h

theorem triangle (h : Near (k+k) x y) (g : Near (k+k) y z) : Near k x z := by
  obtain ⟨d,a,c,f,p,u,v,w⟩ := triple x y z
  have e := Nat.add_le_add ((close p u v).mp h) ((close p v w).mp g)
  rw [← nat_add_mul] at e
  apply (close p u w).mpr
  rw [← sub_cancel a c f]
  apply Nat.le_trans (Nat.mul_le_mul_right k (abs_sum _ _))
  apply Z.unscale (c:=2) _ (Nat.zero_lt_succ _)
  rw [nat_mul_assoc,Nat.mul_two,Nat.mul_two]
  exact e
end Q
end SedenionPG32.CD
