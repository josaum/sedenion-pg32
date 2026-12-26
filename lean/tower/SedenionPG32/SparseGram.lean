import SedenionPG32.CDShape
import SedenionPG32.SparseSplit
/- Based on PG32-Sparse-Supports, SparseGram. The slot invariant allows zero coefficients. -/

/- The ambient inner product from recursive finite sums. Equality of
   predicates or functions is never needed. -/
namespace SedenionPG32.CD.Sparse
open V Scalar
variable {n : Level} {R : Type} [Scalar R]

omit [Scalar R] in
theorem combine {a b c d : R} (f : R → R → R) (e : a = b) (g : c = d) :
    f a c = f b d := by rw [e,g]

def total : {l : Level} → Vec l R → R
  | .base, f => f pt
  | .next _, f => total (fun j => f (lo j)) + total (fun j => f (hi j))

theorem totalEq {f g : Vec n R} (h : ∀ j, f j = g j) : total f = total g := by
  induction n with
  | base => exact h pt
  | next n ih =>
    rw [total, total]
    exact combine (· + ·) (ih (fun i => h (lo i))) (ih (fun i => h (hi i)))

theorem totalPerm (u : V n) (f : Vec n R) :
    total (fun j => f (u ⊹ j)) = total f := by
  induction u with
  | pt => rfl
  | lo i ih =>
    rw [total, total]
    exact combine (· + ·) (ih (fun j => f (lo j))) (ih (fun j => f (hi j)))
  | hi i ih =>
    rw [total, total, addC]
    exact combine (· + ·) (ih (fun j => f (lo j))) (ih (fun j => f (hi j)))

theorem rearrange (a b c d : R) : (a+b)+(c+d) = (a+c)+(b+d) := by
  rw [addA, ← addA b c, addC b c, addA c b, ← addA]

theorem totalAdd (f g : Vec n R) :
    total (fun j => f j + g j) = total f + total g := by
  induction n with
  | base => rfl
  | next n ih =>
    rw [total, total, total, ih (fun i => f (lo i)) (fun i => g (lo i)),
        ih (fun i => f (hi i)) (fun i => g (hi i)), rearrange]

theorem totalMul (a : R) (f : Vec n R) : total (fun j => a * f j) = a * total f := by
  induction n with
  | base => rfl
  | next n ih =>
    rw [total, total, ih (fun i => f (lo i)), ih (fun i => f (hi i)), dist]

theorem totalNeg (f : Vec n R) : total (fun j => -f j) = -total f := by
  induction n with
  | base => rfl
  | next n ih =>
    rw [total, total, ih (fun i => f (lo i)), ih (fun i => f (hi i)), negA]

def dot (x y : Vec n R) : R := total (fun j => x j * y j)

theorem dotEq {f g u v : Vec n R} (a : ∀ j, f j = g j) (b : ∀ j, u j = v j) :
    dot f u = dot g v :=
  totalEq (fun j => combine (· * ·) (a j) (b j))

theorem dotSwap (x y : Vec n R) : dot x y = dot y x :=
  totalEq fun _ => mulC _ _

theorem dotAdd (x y w : Vec n R) :
    dot x (fun j => y j + w j) = dot x y + dot x w :=
  (totalEq (fun i => dist (x i) (y i) (w i))).trans
    (totalAdd (fun i => x i * y i) (fun i => x i * w i))

theorem dotMul (a : R) (x y : Vec n R) :
    dot x (fun j => a * y j) = a * dot x y := by
  unfold dot
  rw [← totalMul]
  apply totalEq
  intro i
  rw [← mulA, mulC _ a, mulA]

theorem dotNeg (x y : Vec n R) : dot x (fun j => -y j) = -dot x y :=
  (totalEq (fun i => mulN (x i) (y i))).trans (totalNeg _)

theorem phaseShift (b : Bool) (x y : R) : phase b x * y = x * phase b y := by
  rw [mulC, ← phase_mul, mulC y x, phase_mul]

theorem adjointL {i : V n} (d : i ≠ z) (x y : Vec n R) :
    dot (L i x) y = -dot x (L i y) := by
  rw [← dotNeg]
  unfold dot
  rw [← totalPerm i (fun j => L i x j * y j)]
  apply totalEq
  intro j
  unfold L
  rw [cancel]
  change _ = x j * -phase (s i (i ⊹ j)) (y (i ⊹ j))
  rw [(adj i j).1, imag d]
  have e : (true ^^ s i j) = !(s i j) := by cases s i j <;> rfl
  rw [e, phase_flip, negN, phaseShift]

theorem adjointMix (S : V n → Prop) (t : Terms n R) (v : Shape S t) (x y : Vec n R) :
    dot (mix t x) y = -dot x (mix t y) := by
  induction t generalizing S with
  | nil =>
    rw [← dotNeg]
    apply totalEq
    intro i
    change 0 * y i = x i * -0
    rw [zeroN, mulZ, zeroM]
  | cons p t ih =>
    obtain ⟨i,a⟩ := p
    obtain ⟨d,_,w⟩ := v
    change dot (fun j => a * L i x j + mix t x j) y =
      -dot x (fun j => a * L i y j + mix t y j)
    rw [dotSwap, dotAdd, dotAdd x, dotMul, dotMul, dotSwap y (L i x),
      dotSwap y (mix t x), adjointL d, ih _ w, mulN, negA]

/-- A common supported left operand multiplies every ambient inner product
    by exactly its squared coefficient norm. -/
theorem gramLeft (S : V n → Prop) (ok : Compatible S) (r : R) (t : Terms n R)
    (v : Shape S t) (x y : Vec n R) :
    dot (product r t x) (product r t y) = (r*r + weight t) * dot x y := by
  have lift := dotEq (fun j => (rfl : x j = x j)) (Slots.norm_identity S ok r t v y)
  rw [dotAdd, dotMul, dotNeg, dotMul] at lift
  change dot (fun j => r * x j + mix t x j) (product r t y) = _
  rw [dotSwap, dotAdd, dotMul, dotSwap _ x, dotSwap _ (mix t x), adjointMix S t v]
  exact lift

theorem twoNeg (a b : R) : -a * -b = a*b := by
  rw [mulN, mulC (-a), mulN, negN, mulC]

theorem conjugateDot (x y : Vec n R) :
    dot (fun j => -star x j) (fun j => -star y j) = dot x y := by
  apply totalEq
  intro i
  rw [twoNeg,star,star]
  cases bar i
  · rfl
  · exact twoNeg _ _

/-- Right multiplication is the orientation used for a variable room vector. -/
theorem gramRight (S : V n → Prop) (ok : Compatible S) (r : R) (t : Terms n R)
    (v : Shape S t) (x y : Vec n R) :
    dot (rightProduct r t x) (rightProduct r t y) = (r*r + weight t) * dot x y := by
  have w := gramLeft S ok (-r) t v (star x) (star y)
  have e := dotEq (Slots.star_right S r t v x) (Slots.star_right S r t v y)
  have q : dot (star x) (star y) = dot x y := by
    apply totalEq
    intro i
    unfold star
    cases bar i
    · rfl
    · exact twoNeg _ _
  rw [e, conjugateDot, twoNeg, q] at w
  exact w

end SedenionPG32.CD.Sparse
