import SedenionPG32.CDClassification

namespace SedenionPG32.CD
open Scalar
variable {n : Level} {R : Type} [Scalar R]

def star (y : Vec n R) (k : V n) := phase (bar k) (y k)
def rightUnit (i : V n) (y : Vec n R) (k : V n) : R :=
  phase (s (i ⊹ k) i) (y (i ⊹ k))

def rightMix : Terms n R → Vec n R → V n → R
  | [], _, _ => 0
  | (i,a) :: t, y, k => a * rightUnit i y k + rightMix t y k

/-- y (r + sum a_i e_i), with y arbitrary in the ambient algebra. -/
def rightProduct (r : R) (t : Terms n R) (y : Vec n R) (k : V n) :=
  r * y k + rightMix t y k

def RightFree (R : Type) [Scalar R] (S : V n → Prop) : Prop :=
  ∀ (r : R) (t : Terms n R), Valid S t → (r ≠ 0 ∨ t ≠ []) →
    ∀ y : Vec n R, (∀ k, rightProduct r t y k = 0) → ∀ k, y k = 0

theorem phase_twice (b : Bool) (x : R) : phase b (phase b x) = x := by
  rw [phase_xor, Bool.xor_self]; rfl

theorem star_right_unit {i : V n} (d : i ≠ z) (y : Vec n R) (k : V n) :
    star (rightUnit i y) k = -L i (star y) k := by
  unfold star rightUnit L
  rw [phase_xor,phase_xor,reverse i (i ⊹ k),cancel,imag d,← phase_flip]
  congr 1
  cases bar (i ⊹ k) <;> cases bar k <;> cases s i (i ⊹ k) <;> rfl

theorem star_right_mix (S : V n → Prop) (t : Terms n R) (v : Valid S t) (y : Vec n R)
    (k : V n) : star (rightMix t y) k = -mix t (star y) k := by
  induction t generalizing S with
  | nil =>
    change phase _ 0 = -(0 : R)
    rw [phase_zero,zeroN]
  | cons p t ih =>
    obtain ⟨i,a⟩ := p
    obtain ⟨d,_,_,q⟩ := v
    change phase (bar k) (a*rightUnit i y k + rightMix t y k) =
      -(a*L i (star y) k + mix t (star y) k)
    rw [phase_add,phase_mul,negA]
    change a * star (rightUnit i y) k + star (rightMix t y) k = _
    rw [star_right_unit d,ih _ q,mulN]

theorem star_right (S : V n → Prop) (r : R) (t : Terms n R)
    (v : Valid S t) (y : Vec n R) (k : V n) :
    product (-r) t (star y) k = -star (rightProduct r t y) k := by
  change -r * star y k + mix t (star y) k = -phase (bar k) (r*y k + rightMix t y k)
  rw [phase_add,phase_mul,negA]
  change -r * star y k + mix t (star y) k = -(r*star y k) + -star (rightMix t y) k
  rw [star_right_mix S t v, negN, mulC (-r), mulN, mulC _ r]

theorem both_sides {S : V n → Prop} (ok : Compatible S) : Free R S ∧ RightFree R S := by
  refine ⟨free_of_compatible ok,?_⟩
  intro r t v ne y p k
  have d : -r ≠ 0 ∨ t ≠ [] := by
    cases ne with
    | inr q => exact .inr q
    | inl h =>
      apply Or.inl
      intro e; have q := congrArg Neg.neg e
      rw [negN,zeroN] at q; exact h q
  have q : ∀ j, product (-r) t (star y) j = 0 := by
    intro j; rw [star_right S r t v,star,p,phase_zero,zeroN]
  have a := free_of_compatible ok (-r) t v d _ q k
  have b := congrArg (phase (bar k)) a
  unfold star at b
  rw [phase_twice,phase_zero] at b
  exact b

theorem two_sided_classification (R : Type) [Scalar R] (k : Nat)
    (S : V (stage k) → Prop) [DecidablePred S] (cl : Closed S) :
    (Free R S ∧ RightFree R S) ↔ ∃ b : Block k, ∀ i, S i → carrier k b i :=
  ⟨fun p => (free_cells R k S cl).mp p.1,
   fun h => both_sides ((classification k S cl).mpr h)⟩

end SedenionPG32.CD
