import SedenionPG32.CDBothSides

namespace SedenionPG32.CD
open Scalar
variable {n : Level} {R : Type}

/-- Imaginary slots may have zero coefficients, even at every approximation.
    The index condition is independent of all tests for real equality. -/
def Shape (S : V n → Prop) : Terms n R → Prop
  | [] => True
  | (i,_) :: t => i ≠ z ∧ S i ∧ Shape (fun j => S j ∧ i ≠ j) t

namespace Slots
variable [Scalar R]
theorem mix_anti (i : V n) (S : V n → Prop) (t : Terms n R)
    (ok : ∀ j, S j → j ≠ z → Anti i j) (v : Shape S t) (y : Vec n R) (k : V n) :
    mix t (L i y) k = -L i (mix t y) k := by
  induction t generalizing S with
  | nil =>
    change (0 : R) = -phase (s i (i ⊹ k)) 0
    rw [phase_zero, zeroN]
  | cons p t ih =>
    obtain ⟨j,a⟩ := p
    obtain ⟨dj,sj,vt⟩ := v
    have e := ih _ (fun b h => ok b h.1) vt
    have f : L i (mix ((j,a)::t) y) k = a * L i (L j y) k + L i (mix t y) k :=
      L_linear i a (fun _ => rfl) k
    rw [f, negA, mix, e, L_anti (ok j sj dj).symm, mulN]

theorem mix_square (S : V n → Prop) (t : Terms n R) (ok : Compatible S)
    (v : Shape S t) (y : Vec n R) (k : V n) :
    mix t (mix t y) k = -(weight t * y k) := by
  induction t generalizing S with
  | nil => change 0 = -(0 * y k); rw [mulZ, zeroN]
  | cons p t ih =>
    obtain ⟨i,a⟩ := p
    obtain ⟨x,si,vt⟩ := v
    let T := fun j => S j ∧ i ≠ j
    have ct : Compatible T := compatible_mono (fun _ h => h.1) ok
    have q : ∀ j, T j → j ≠ z → Anti i j := fun j h hne => ok _ _ si h.1 x hne h.2
    have f : ∀ j, mix ((i,a)::t) y j = a * L i y j + mix t y j := fun _ => rfl
    rw [mix, L_linear i a f, mix_linear t a f, L_sq x, ih T ct vt, weight]
    have h := mix_anti i T t q vt y k
    rw [h]
    exact cross _ _ _ _

theorem norm_identity (S : V n → Prop) (ok : Compatible S)
    (r : R) (t : Terms n R) (v : Shape S t) (y : Vec n R) (k : V n) :
    r * product r t y k + -mix t (product r t y) k = (r*r + weight t) * y k := by
  have h : ∀ k, product r t y k = r*y k + mix t y k := fun _ => rfl
  rw [mix_linear t r h, mix_square S t ok v, h, dist, negA, negN, addA,
      ← addA (r * mix t y k), addN, zeroA, distR, mulA]

theorem star_right_mix (S : V n → Prop) (t : Terms n R) (v : Shape S t) (y : Vec n R)
    (k : V n) : star (rightMix t y) k = -mix t (star y) k := by
  induction t generalizing S with
  | nil =>
    change phase _ 0 = -(0 : R)
    rw [phase_zero,zeroN]
  | cons p t ih =>
    obtain ⟨i,a⟩ := p
    obtain ⟨d,_,q⟩ := v
    change phase (bar k) (a*rightUnit i y k + rightMix t y k) =
      -(a*L i (star y) k + mix t (star y) k)
    rw [phase_add,phase_mul,negA]
    change a * star (rightUnit i y) k + star (rightMix t y) k = _
    rw [star_right_unit d,ih _ q,mulN]

theorem star_right (S : V n → Prop) (r : R) (t : Terms n R)
    (v : Shape S t) (y : Vec n R) (k : V n) :
    product (-r) t (star y) k = -star (rightProduct r t y) k := by
  change -r * star y k + mix t (star y) k = -phase (bar k) (r*y k + rightMix t y k)
  rw [phase_add,phase_mul,negA]
  change -r * star y k + mix t (star y) k = -(r*star y k) + -star (rightMix t y) k
  rw [star_right_mix S t v, negN, mulC (-r), mulN, mulC _ r]


end Slots
end SedenionPG32.CD
