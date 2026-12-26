import SedenionPG32.CDClassification
/- Elementary integer identities adapted from josaum/sedenion-pg32, Geometry.lean, section ZArith. -/
namespace SedenionPG32.CD
section ZArith
set_option linter.deprecated false

namespace Z

theorem S_succ (m n : Nat) : Int.subNatNat (m + 1) (n + 1) = Int.subNatNat m n := by
  unfold Int.subNatNat
  rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

theorem S_add (m n : Nat) : ∀ k : Nat, Int.subNatNat (m + k) (n + k) = Int.subNatNat m n
  | 0 => rfl
  | k + 1 => (S_succ (m + k) (n + k)).trans (S_add m n k)

theorem S_zero_right (m : Nat) : Int.subNatNat m 0 = Int.ofNat m := by
  unfold Int.subNatNat
  rw [Nat.zero_sub, Nat.sub_zero]

theorem S_zero_left : ∀ n : Nat, Int.subNatNat 0 n = Int.negOfNat n
  | 0 => rfl
  | _ + 1 => rfl

theorem repr : ∀ x : Int, ∃ a b : Nat, x = Int.subNatNat a b
  | Int.ofNat a => ⟨a, 0, (S_zero_right a).symm⟩
  | Int.negSucc a => ⟨0, a + 1, rfl⟩

theorem canon (a b : Nat) : ∃ x1 x2 t : Nat, a = x1 + t ∧ b = x2 + t ∧ (x1 = 0 ∨ x2 = 0) :=
  (Nat.le_total a b).elim
    (fun h => match Nat.le.dest h with
      | ⟨k, hk⟩ => ⟨0, k, a, (Nat.zero_add a).symm, hk.symm.trans (Nat.add_comm a k), Or.inl rfl⟩)
    (fun h => match Nat.le.dest h with
      | ⟨k, hk⟩ => ⟨k, 0, b, hk.symm.trans (Nat.add_comm b k), (Nat.zero_add b).symm, Or.inr rfl⟩)

theorem S_canon (a b : Nat) : ∃ x1 x2 : Nat, Int.subNatNat a b = Int.subNatNat x1 x2 ∧
    (x1 = 0 ∨ x2 = 0) ∧ ∃ t, a = x1 + t ∧ b = x2 + t :=
  match canon a b with
  | ⟨x1, x2, t, ha, hb, hz⟩ =>
    ⟨x1, x2, by rw [ha, hb]; exact S_add x1 x2 t, hz, t, ha, hb⟩

theorem zero_add_negOfNat : ∀ q : Nat, (0 : Int) + Int.negOfNat q = Int.negOfNat q
  | 0 => rfl
  | _ + 1 => rfl

theorem negOfNat_add_negOfNat : ∀ p q : Nat, Int.negOfNat p + Int.negOfNat q = Int.negOfNat (p + q)
  | 0, q => (zero_add_negOfNat q).trans (congrArg Int.negOfNat (Nat.zero_add q).symm)
  | _ + 1, 0 => rfl
  | p + 1, q + 1 => by
    show Int.negSucc (Nat.succ (p + q)) = Int.negOfNat (p + 1 + (q + 1))
    rw [Nat.add_succ, Nat.succ_add]
    rfl

theorem ofNat_add_negOfNat (p : Nat) : ∀ q : Nat, Int.ofNat p + Int.negOfNat q = Int.subNatNat p q
  | 0 => (S_zero_right p).symm
  | _ + 1 => rfl

theorem negOfNat_add_ofNat : ∀ p q : Nat, Int.negOfNat p + Int.ofNat q = Int.subNatNat q p
  | 0, q => by
    show Int.ofNat (0 + q) = _
    rw [Nat.zero_add, S_zero_right]
  | _ + 1, _ => rfl

theorem add_canon (x1 x2 y1 y2 : Nat) (hx : x1 = 0 ∨ x2 = 0) (hy : y1 = 0 ∨ y2 = 0) :
    Int.subNatNat x1 x2 + Int.subNatNat y1 y2 = Int.subNatNat (x1 + y1) (x2 + y2) := by
  cases hx with
  | inl h1 =>
    subst h1
    cases hy with
    | inl h2 =>
      subst h2
      rw [S_zero_left, S_zero_left, negOfNat_add_negOfNat, S_zero_left]
    | inr h2 =>
      subst h2
      rw [S_zero_left, S_zero_right, negOfNat_add_ofNat, Nat.zero_add, Nat.add_zero]
  | inr h1 =>
    subst h1
    cases hy with
    | inl h2 =>
      subst h2
      rw [S_zero_left, S_zero_right, ofNat_add_negOfNat, Nat.zero_add, Nat.add_zero]
    | inr h2 =>
      subst h2
      rw [S_zero_right, S_zero_right, S_zero_right]
      rfl

theorem S_add_S (a b c d : Nat) :
    Int.subNatNat a b + Int.subNatNat c d = Int.subNatNat (a + c) (b + d) :=
  match S_canon a b, S_canon c d with
  | ⟨x1, x2, hx, hzx, t, ha, hb⟩, ⟨y1, y2, hy, hzy, u, hc, hd⟩ => by
    rw [hx, hy, add_canon x1 x2 y1 y2 hzx hzy, ha, hb, hc, hd,
        Nat.add_add_add_comm x1 t y1 u, Nat.add_add_add_comm x2 t y2 u, S_add]

theorem add_comm (x y : Int) : x + y = y + x :=
  match repr x, repr y with
  | ⟨a, b, hx⟩, ⟨c, d, hy⟩ => by
    rw [hx, hy, S_add_S, S_add_S, Nat.add_comm a c, Nat.add_comm b d]

theorem add_assoc (x y z : Int) : x + y + z = x + (y + z) :=
  match repr x, repr y, repr z with
  | ⟨a, b, hx⟩, ⟨c, d, hy⟩, ⟨e, f, hz⟩ => by
    rw [hx, hy, hz, S_add_S, S_add_S, S_add_S, S_add_S, Nat.add_assoc a c e, Nat.add_assoc b d f]

theorem add_zero (x : Int) : x + 0 = x := Int.add_zero x
theorem zero_add (x : Int) : 0 + x = x := (add_comm 0 x).trans (Int.add_zero x)

theorem neg_canon (x1 x2 : Nat) (hx : x1 = 0 ∨ x2 = 0) :
    -Int.subNatNat x1 x2 = Int.subNatNat x2 x1 := by
  cases hx with
  | inl h =>
    subst h
    rw [S_zero_left, S_zero_right]
    cases x2 with
    | zero => rfl
    | succ n => rfl
  | inr h =>
    subst h
    rw [S_zero_left, S_zero_right]
    rfl

theorem neg_S (a b : Nat) : -Int.subNatNat a b = Int.subNatNat b a :=
  match S_canon a b with
  | ⟨x1, x2, hx, hz, t, ha, hb⟩ => by
    rw [hx, neg_canon x1 x2 hz, ha, hb, S_add]

theorem add_right_neg (a : Int) : a + -a = 0 :=
  match repr a with
  | ⟨m, n, h⟩ => by
    rw [h, neg_S, S_add_S, Nat.add_comm n m]
    exact Int.subNatNat_self (m + n)

theorem neg_add {a b : Int} : -(a + b) = -a + -b :=
  match repr a, repr b with
  | ⟨m, n, ha⟩, ⟨p, q, hb⟩ => by
    rw [ha, hb, S_add_S, neg_S, neg_S, neg_S, S_add_S]

theorem sub_self (a : Int) : a - a = 0 := by
  rw [Int.sub_eq_add_neg]
  exact add_right_neg a

theorem sub_zero (a : Int) : a - 0 = a := Int.add_zero a

theorem add_sub_cancel (a b : Int) : a + b - b = a := by
  rw [Int.sub_eq_add_neg, add_assoc, add_right_neg, Int.add_zero]

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nat_mul_assoc : ∀ a b c : Nat, (a * b) * c = a * (b * c)
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, nat_mul_assoc a b c]

theorem negOfNat_mul_ofNat : ∀ a b : Nat, Int.negOfNat a * Int.ofNat b = Int.negOfNat (a * b)
  | 0, b => by
    show Int.ofNat (0 * b) = Int.negOfNat (0 * b)
    rw [Nat.zero_mul]
    rfl
  | _ + 1, _ => rfl

theorem negOfNat_mul_negOfNat : ∀ a b : Nat, Int.negOfNat a * Int.negOfNat b = Int.ofNat (a * b)
  | 0, 0 => rfl
  | 0, b + 1 => by
    show Int.negOfNat (0 * Nat.succ b) = Int.ofNat (0 * (b + 1))
    rw [Nat.zero_mul]
    rfl
  | a + 1, 0 => by
    show Int.negOfNat (Nat.succ a * 0) = Int.ofNat ((a + 1) * 0)
    rfl
  | _ + 1, _ + 1 => rfl

theorem ofNat_mul_negOfNat' (a b : Nat) : Int.ofNat a * Int.negOfNat b = Int.negOfNat (a * b) :=
  Int.ofNat_mul_negOfNat a b

theorem mul_canon (x1 x2 y1 y2 : Nat) (hx : x1 = 0 ∨ x2 = 0) (hy : y1 = 0 ∨ y2 = 0) :
    Int.subNatNat x1 x2 * Int.subNatNat y1 y2 =
      Int.subNatNat (x1 * y1 + x2 * y2) (x1 * y2 + x2 * y1) := by
  cases hx with
  | inl h1 =>
    subst h1
    cases hy with
    | inl h2 =>
      subst h2
      rw [S_zero_left, S_zero_left, negOfNat_mul_negOfNat, Nat.zero_mul, Nat.zero_mul,
          Nat.zero_add, Nat.mul_zero, Nat.add_zero, S_zero_right]
    | inr h2 =>
      subst h2
      rw [S_zero_left, S_zero_right, negOfNat_mul_ofNat, Nat.zero_mul, Nat.zero_add,
          Nat.zero_add]
      exact (S_zero_left _).symm
  | inr h1 =>
    subst h1
    cases hy with
    | inl h2 =>
      subst h2
      rw [S_zero_left, S_zero_right, ofNat_mul_negOfNat', Nat.zero_mul, Nat.add_zero]
      exact (S_zero_left _).symm
    | inr h2 =>
      subst h2
      rw [S_zero_right, S_zero_right, Nat.mul_zero, Nat.mul_zero, Nat.zero_mul, Nat.add_zero,
          Nat.add_zero, S_zero_right]
      rfl

theorem shift_left (a b c d t : Nat) :
    Int.subNatNat ((a + t) * c + (b + t) * d) ((a + t) * d + (b + t) * c) =
      Int.subNatNat (a * c + b * d) (a * d + b * c) := by
  rw [nat_add_mul, nat_add_mul, nat_add_mul, nat_add_mul,
      Nat.add_add_add_comm (a * c) (t * c) (b * d) (t * d),
      Nat.add_add_add_comm (a * d) (t * d) (b * c) (t * c),
      Nat.add_comm (t * d) (t * c), S_add]

theorem shift_right (a b c d u : Nat) :
    Int.subNatNat (a * (c + u) + b * (d + u)) (a * (d + u) + b * (c + u)) =
      Int.subNatNat (a * c + b * d) (a * d + b * c) := by
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      Nat.add_add_add_comm (a * c) (a * u) (b * d) (b * u),
      Nat.add_add_add_comm (a * d) (a * u) (b * c) (b * u), S_add]

theorem S_mul_S (a b c d : Nat) :
    Int.subNatNat a b * Int.subNatNat c d = Int.subNatNat (a * c + b * d) (a * d + b * c) :=
  match S_canon a b, S_canon c d with
  | ⟨x1, x2, hx, hzx, t, ha, hb⟩, ⟨y1, y2, hy, hzy, u, hc, hd⟩ => by
    rw [hx, hy, mul_canon x1 x2 y1 y2 hzx hzy, ha, hb, hc, hd, shift_left, shift_right]

theorem mul_comm (x y : Int) : x * y = y * x :=
  match repr x, repr y with
  | ⟨a, b, hx⟩, ⟨c, d, hy⟩ => by
    rw [hx, hy, S_mul_S, S_mul_S, Nat.mul_comm a c, Nat.mul_comm b d, Nat.mul_comm a d,
        Nat.mul_comm b c, Nat.add_comm (d * a)]

theorem mul_add (x y z : Int) : x * (y + z) = x * y + x * z :=
  match repr x, repr y, repr z with
  | ⟨a, b, hx⟩, ⟨c, d, hy⟩, ⟨e, f, hz⟩ => by
    rw [hx, hy, hz, S_add_S, S_mul_S, S_mul_S, S_mul_S, S_add_S, Nat.mul_add, Nat.mul_add,
        Nat.mul_add, Nat.mul_add, Nat.add_add_add_comm (a * c) (a * e) (b * d) (b * f),
        Nat.add_add_add_comm (a * d) (a * f) (b * c) (b * e)]

theorem add_mul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

theorem negOfNat_mul_negSucc : ∀ a b : Nat, Int.negOfNat a * Int.negSucc b = Int.ofNat (a * b.succ)
  | 0, b => by
    show Int.negOfNat (0 * b.succ) = Int.ofNat (0 * b.succ)
    rw [Nat.zero_mul]
    rfl
  | _ + 1, _ => rfl

theorem mul_assoc : ∀ x y z : Int, (x * y) * z = x * (y * z)
  | Int.ofNat a, Int.ofNat b, Int.ofNat c => congrArg Int.ofNat (nat_mul_assoc a b c)
  | Int.ofNat a, Int.ofNat b, Int.negSucc c =>
    (congrArg Int.negOfNat (nat_mul_assoc a b c.succ)).trans (Int.ofNat_mul_negOfNat a (b * c.succ)).symm
  | Int.ofNat a, Int.negSucc b, Int.ofNat c =>
    (negOfNat_mul_ofNat (a * b.succ) c).trans
      ((congrArg Int.negOfNat (nat_mul_assoc a b.succ c)).trans (Int.ofNat_mul_negOfNat a (b.succ * c)).symm)
  | Int.ofNat a, Int.negSucc b, Int.negSucc c =>
    (negOfNat_mul_negSucc (a * b.succ) c).trans (congrArg Int.ofNat (nat_mul_assoc a b.succ c.succ))
  | Int.negSucc a, Int.ofNat b, Int.ofNat c =>
    (negOfNat_mul_ofNat (a.succ * b) c).trans (congrArg Int.negOfNat (nat_mul_assoc a.succ b c))
  | Int.negSucc a, Int.ofNat b, Int.negSucc c =>
    (negOfNat_mul_negSucc (a.succ * b) c).trans
      ((congrArg Int.ofNat (nat_mul_assoc a.succ b c.succ)).trans (Int.negSucc_mul_negOfNat a (b * c.succ)).symm)
  | Int.negSucc a, Int.negSucc b, Int.ofNat c =>
    (congrArg Int.ofNat (nat_mul_assoc a.succ b.succ c)).trans (Int.negSucc_mul_negOfNat a (b.succ * c)).symm
  | Int.negSucc a, Int.negSucc b, Int.negSucc c =>
    congrArg Int.negOfNat (nat_mul_assoc a.succ b.succ c.succ)

theorem neg_mul (a b : Int) : -a * b = -(a * b) :=
  match repr a, repr b with
  | ⟨m, n, ha⟩, ⟨p, q, hb⟩ => by
    rw [ha, hb, neg_S, S_mul_S, S_mul_S, neg_S, Nat.add_comm (n * p), Nat.add_comm (n * q)]

theorem mul_neg (a b : Int) : a * -b = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_mul_neg (a b : Int) : -a * -b = a * b := by
  rw [neg_mul, mul_neg, Int.neg_neg]

theorem nat_add_sub_cancel (n : Nat) : ∀ m : Nat, n + m - m = n
  | 0 => rfl
  | m + 1 => (Nat.succ_sub_succ (n + m) m).trans (nat_add_sub_cancel n m)

end Z
end ZArith
namespace Integer

def pos (x : Int) := ∃ k : Nat, x = Int.ofNat (k+1)

theorem as_pos {m : Nat} (h : 0 < m) : pos (Int.ofNat m) := by
  cases m with
  | zero => exact False.elim (Nat.lt_irrefl _ h)
  | succ k => exact ⟨k,rfl⟩

theorem positive_ne {x : Int} (h : pos x) : x ≠ 0 := by
  obtain ⟨k,e⟩ := h
  rw [e]
  intro a; cases a

theorem sq_pos {x : Int} (h : x ≠ 0) : pos (x*x) := by
  cases x with
  | ofNat k =>
    cases k with
    | zero => exact False.elim (h rfl)
    | succ k => exact as_pos (Nat.mul_pos (Nat.zero_lt_succ k) (Nat.zero_lt_succ k))
  | negSucc k => exact as_pos (Nat.mul_pos (Nat.zero_lt_succ k) (Nat.zero_lt_succ k))

theorem extend (a : Int) {b : Int} (h : pos b) : pos (a*a+b) := by
  obtain ⟨k,e⟩ := h
  subst b
  cases a with
  | ofNat m => exact ⟨m*m + k, rfl⟩
  | negSucc m => exact ⟨(m+1)*(m+1) + k, rfl⟩

theorem zMul (a : Int) : 0*a = 0 := by
  rw [← Z.add_right_neg 1, Z.add_mul, Z.neg_mul, Z.add_right_neg, Z.add_right_neg]

theorem domain (x y : Int) (hx : x ≠ 0) (h : x*y = 0) : y = 0 := by
  by_cases hy : y = 0
  · exact hy
  obtain ⟨a,ha⟩ := sq_pos hx
  obtain ⟨b,hb⟩ := sq_pos hy
  have p : pos ((x*x)*(y*y)) := by
    rw [ha,hb]
    exact as_pos (Nat.mul_pos (Nat.zero_lt_succ a) (Nat.zero_lt_succ b))
  have q : (x*x)*(y*y) = 0 := by
    rw [Z.mul_assoc x x, ← Z.mul_assoc x y, h, zMul, Z.mul_comm, zMul]
  exact False.elim (positive_ne p q)

end Integer

instance intScalar : Scalar Int where
  one_ne := by decide
  addC := Z.add_comm
  addA := Z.add_assoc
  addZ := Z.add_zero
  addN := Z.add_right_neg
  negA := fun _ _ => Z.neg_add
  negN := Int.neg_neg
  mulC := Z.mul_comm
  mulA := Z.mul_assoc
  mulI := Int.one_mul
  mulZ := Integer.zMul
  mulN := Z.mul_neg
  dist := Z.mul_add
  domain := Integer.domain
  Pos := Integer.pos
  pos_ne := Integer.positive_ne
  sq_pos := Integer.sq_pos
  extend := Integer.extend

end SedenionPG32.CD
