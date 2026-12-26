import SedenionPG32.CDCells

namespace SedenionPG32.CD
open V
/-- Scalar hypotheses used by the proof. A linearly ordered integral domain
    supplies them with Pos x := 0 < x. No division or completeness is needed. -/
class Scalar (R : Type) extends Add R, Neg R, Mul R, Zero R, OfNat R 1 where
  one_ne : (1 : R) ≠ 0
  addC : ∀ a b : R, a + b = b + a
  addA : ∀ a b c : R, (a + b) + c = a + (b + c)
  addZ : ∀ a : R, a + 0 = a
  addN : ∀ a : R, a + -a = 0
  negA : ∀ a b : R, -(a + b) = -a + -b
  negN : ∀ a : R, - -a = a
  mulC : ∀ a b : R, a * b = b * a
  mulA : ∀ a b c : R, (a * b) * c = a * (b * c)
  mulI : ∀ a : R, 1 * a = a
  mulZ : ∀ a : R, 0 * a = 0
  mulN : ∀ a b : R, a * -b = -(a * b)
  dist : ∀ a b c : R, a * (b + c) = a * b + a * c
  domain : ∀ a b : R, a ≠ 0 → a * b = 0 → b = 0
  Pos : R → Prop
  pos_ne : ∀ {a : R}, Pos a → a ≠ 0
  sq_pos : ∀ {a : R}, a ≠ 0 → Pos (a*a)
  extend : ∀ (a : R) {b : R}, Pos b → Pos (a*a+b)

open Scalar
variable {n : Level} {R : Type} [Scalar R]

theorem zeroA (a : R) : 0 + a = a := (addC _ _).trans (addZ a)
theorem zeroN : -(0 : R) = 0 := (zeroA _).symm.trans (addN 0)
theorem zeroM (a : R) : a * 0 = 0 := (mulC _ _).trans (mulZ a)
theorem distR (a b c : R) : (a+b)*c = a*c+b*c := by
  rw [mulC, dist, mulC c a, mulC c b]

def phase (t : Bool) (x : R) := if t then -x else x

theorem phase_add (t : Bool) (x y : R) : phase t (x+y) = phase t x + phase t y := by
  cases t
  · rfl
  · exact negA x y

theorem phase_neg (t : Bool) (x : R) : phase t (-x) = -phase t x := by cases t <;> rfl
theorem phase_flip (t : Bool) (x : R) : phase (!t) x = -phase t x := by
  cases t
  · rfl
  · exact (negN x).symm

theorem phase_mul (t : Bool) (a x : R) : phase t (a*x) = a * phase t x := by
  cases t
  · rfl
  · exact (mulN a x).symm

theorem phase_zero (t : Bool) : phase t (0 : R) = 0 := by
  cases t
  · rfl
  · exact zeroN

theorem phase_xor (t u : Bool) (x : R) : phase t (phase u x) = phase (u ^^ t) x := by
  cases t <;> cases u <;> first | rfl | exact negN _

abbrev Vec (n : Level) (R : Type) := V n → R
/-- The k-th output coefficient of e_i times y. Its unique input column is i+k. -/
def L (i : V n) (y : Vec n R) (k : V n) : R := phase (s i (i ⊹ k)) (y (i ⊹ k))

theorem L_linear (i : V n) (a : R) {y f g : Vec n R} (h : ∀ k, y k = a*f k + g k)
    (k : V n) : L i y k = a * L i f k + L i g k := by
  unfold L
  rw [h, phase_add, phase_mul]

theorem L_sub (i : V n) (f g : Vec n R) (k : V n) :
    L i (fun j => f j + -g j) k = L i f k + -L i g k := by
  unfold L; rw [phase_add, phase_neg]

theorem L_twice (i j : V n) (y : Vec n R) (k : V n) :
    L i (L j y) k = phase (chain i j (j ⊹ (i ⊹ k))) (y (j ⊹ (i ⊹ k))) := by
  unfold L chain
  rw [cancel j, phase_xor]

theorem L_sq {i : V n} (a : i ≠ z) (y : Vec n R) (k : V n) :
    L i (L i y) k = -y k := by
  rw [L_twice, cancel]
  unfold chain
  rw [(adj i k).1, imag a]
  cases s i k <;> rfl

theorem L_anti {i j : V n} (a : Anti i j) (y : Vec n R) (k : V n) :
    L i (L j y) k = -L j (L i y) k := by
  rw [L_twice, L_twice, swap j i, a, phase_flip]

/-- Sparse imaginary terms. Valid ensures distinct indices and nonzero coefficients. -/
abbrev Terms (n : Level) (R : Type) := List (V n × R)
def Valid (S : V n → Prop) : Terms n R → Prop
  | [] => True
  | (i,a) :: t => i ≠ z ∧ S i ∧ a ≠ 0 ∧ Valid (fun j => S j ∧ i ≠ j) t

def weight : Terms n R → R
  | [] => 0
  | (_,a) :: t => a*a + weight t

def mix : Terms n R → Vec n R → V n → R
  | [], _, _ => 0
  | (i,a) :: t, y, k => a * L i y k + mix t y k

/-- Product (r + sum a_i e_i) y, with y unrestricted in the ambient algebra. -/
def product (r : R) (t : Terms n R) (y : Vec n R) (k : V n) :=
  r * y k + mix t y k

theorem mix_linear (t : Terms n R) (a : R) {y f g : Vec n R}
    (h : ∀ k, y k = a * f k + g k) (k : V n) :
    mix t y k = a * mix t f k + mix t g k := by
  induction t with
  | nil => change 0 = a * 0 + 0; rw [zeroM, addZ]
  | cons p t ih =>
    obtain ⟨i,b⟩ := p
    simp only [mix]
    rw [L_linear i a h, ih, dist b, ← mulA b a, mulC b a, mulA a b, dist a (b * _),
        addA, addA (a * _), ← addA (b * _), addC (b * _) (a * _), addA (a * _)]

theorem mix_zero (t : Terms n R) {y : Vec n R} (h : ∀ k, y k = 0) (k : V n) :
    mix t y k = 0 := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨i,b⟩ := p
    rw [mix, L, h, phase_zero, zeroM, ih, addZ]

theorem mix_anti (i : V n) (S : V n → Prop) (t : Terms n R)
    (ok : ∀ j, S j → j ≠ z → Anti i j) (v : Valid S t) (y : Vec n R) (k : V n) :
    mix t (L i y) k = -L i (mix t y) k := by
  induction t generalizing S with
  | nil =>
    change (0 : R) = -phase (s i (i ⊹ k)) 0
    rw [phase_zero, zeroN]
  | cons p t ih =>
    obtain ⟨j,a⟩ := p
    obtain ⟨dj,sj,_,vt⟩ := v
    have e := ih _ (fun b h => ok b h.1) vt
    have f : L i (mix ((j,a)::t) y) k = a * L i (L j y) k + L i (mix t y) k :=
      L_linear i a (fun _ => rfl) k
    rw [f, negA, mix, e, L_anti (ok j sj dj).symm, mulN]

theorem cross (a u w x : R) :
    a * (a * -x + u) + (a * -u + -(w*x)) = -((a*a+w)*x) := by
  rw [dist, mulN a u, addA, ← addA (a * u), addN, zeroA, mulN, mulN,
      distR, mulA, negA]

theorem mix_square (S : V n → Prop) (t : Terms n R) (ok : Compatible S)
    (v : Valid S t) (y : Vec n R) (k : V n) :
    mix t (mix t y) k = -(weight t * y k) := by
  induction t generalizing S with
  | nil => change 0 = -(0 * y k); rw [mulZ, zeroN]
  | cons p t ih =>
    obtain ⟨i,a⟩ := p
    obtain ⟨x,si,_,vt⟩ := v
    let T := fun j => S j ∧ i ≠ j
    have ct : Compatible T := compatible_mono (fun _ h => h.1) ok
    have q : ∀ j, T j → j ≠ z → Anti i j := fun j h hne => ok _ _ si h.1 x hne h.2
    have f : ∀ j, mix ((i,a)::t) y j = a * L i y j + mix t y j := fun _ => rfl
    rw [mix, L_linear i a f, mix_linear t a f, L_sq x, ih T ct vt, weight]
    have h := mix_anti i T t q vt y k
    rw [h]
    exact cross _ _ _ _

end SedenionPG32.CD
