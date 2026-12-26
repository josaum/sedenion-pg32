import SedenionPG32.CDProduct
namespace SedenionPG32.CD
open V Scalar
variable {n : Level} {R : Type} [Scalar R]

theorem positive_weight (S : V n → Prop) (t : Terms n R) (v : Valid S t) (ne : t ≠ []) :
    Pos (weight t) := by
  induction t generalizing S with
  | nil => exact False.elim (ne rfl)
  | cons p t ih =>
    obtain ⟨i,a⟩ := p
    obtain ⟨_,_,ha,vt⟩ := v
    rw [weight]
    cases t with
    | nil =>
      change Pos (a*a + 0)
      rw [addZ]
      exact sq_pos ha
    | cons => exact extend a (ih _ vt (by intro e; cases e))

theorem positive_norm (S : V n → Prop) (r : R) (t : Terms n R) (v : Valid S t)
    (ne : r ≠ 0 ∨ t ≠ []) : Pos (r*r + weight t) := by
  cases t with
  | nil =>
    change Pos (r*r + 0)
    rw [addZ]
    exact sq_pos (ne.elim id (fun e => False.elim (e rfl)))
  | cons => exact extend r (positive_weight S _ v (by intro e; cases e))

/-- Operator identity L_(x*) L_x = (r²+Σ a_i²) I, not an associativity assumption. -/
theorem norm_identity (S : V n → Prop) (ok : Compatible S)
    (r : R) (t : Terms n R) (v : Valid S t) (y : Vec n R) (k : V n) :
    r * product r t y k + -mix t (product r t y) k = (r*r + weight t) * y k := by
  have h : ∀ k, product r t y k = r*y k + mix t y k := fun _ => rfl
  rw [mix_linear t r h, mix_square S t ok v, h, dist, negA, negN, addA,
      ← addA (r * mix t y k), addN, zeroA, distR, mulA]

/-- An element supported in S is tested against every right factor, also outside S. -/
def Free (R : Type) [Scalar R] (S : V n → Prop) : Prop :=
  ∀ (r : R) (t : Terms n R), Valid S t → (r ≠ 0 ∨ t ≠ []) →
    ∀ y : Vec n R, (∀ k, product r t y k = 0) → ∀ k, y k = 0

theorem free_of_compatible {S : V n → Prop} (ok : Compatible S) : Free R S := by
  intro r t v ne y h k
  have p := norm_identity S ok r t v y k
  rw [mix_zero t h, h, zeroM, zeroN, addZ] at p
  exact domain _ _ (pos_ne (positive_norm S r t v ne)) p.symm

def unit (R : Type) [Scalar R] (c j : V n) : R := if j = c then 1 else 0

/-- y = e_i e_c - e_j e_c. Parentheses matter. -/
def partner (R : Type) [Scalar R] (i j c k : V n) : R :=
  L i (unit R c) k + -L j (unit R c) k

theorem partner_ne {i j : V n} (d : i ≠ j) (c : V n) :
    partner R i j c (i ⊹ c) ≠ 0 := by
  have q : j ⊹ (i ⊹ c) ≠ c := by
    intro e
    have t := congrArg (fun u => u ⊹ c) e
    change j ⊹ (i ⊹ c) ⊹ c = c ⊹ c at t
    rw [assoc, assoc, self_add, add_z] at t
    exact sum_ne (Ne.symm d) t
  unfold partner L
  rw [cancel, unit, ite_eq_left rfl, unit, ite_eq_right q, phase_zero, zeroN, addZ]
  cases s i c
  · exact one_ne
  · intro e
    change -(1 : R) = 0 at e
    have h := congrArg Neg.neg e
    rw [negN, zeroN] at h
    exact one_ne h

theorem same_column {i j c : V n} (h : chain i j c = chain j i c) (k : V n) :
    L i (L j (unit R c)) k = L j (L i (unit R c)) k := by
  rw [L_twice, L_twice, swap j i]
  by_cases e : i ⊹ (j ⊹ k) = c
  · rw [e, h]
  · rw [unit, ite_eq_right e, phase_zero, phase_zero]

/-- A failure of anticommutation gives an actual product of two nonzero elements. -/
theorem annihilate {i j c : V n} (a : i ≠ z) (b : j ≠ z)
    (h : chain i j c = chain j i c) (k : V n) :
    product (0 : R) [(i,1),(j,1)] (partner R i j c) k = 0 := by
  let e := unit R c
  change 0 * _ + (1 * L i (fun t => L i e t + -L j e t) k +
    (1 * L j (fun t => L i e t + -L j e t) k + 0)) = (0 : R)
  rw [mulZ, zeroA, addZ, mulI, mulI, L_sub, L_sub, L_sq a, L_sq b, negN,
      same_column h, addA, ← addA (-L j (L i e) k), addC (-L j (L i e) k),
      addN, zeroA, addC, addN]

theorem explicit_obstruction (R : Type) [Scalar R] (S : V n → Prop) [DecidablePred S]
    (h : ¬ Compatible S) : ∃ i j c, i ≠ j ∧ Valid S [(i,(1:R)),(j,1)] ∧
      partner R i j c (i ⊹ c) ≠ 0 ∧
      ∀ k, product (0 : R) [(i,1),(j,1)] (partner R i j c) k = 0 := by
  obtain ⟨i,j,c,a,b,x,y,d,w⟩ := bad_column S h
  exact ⟨i,j,c,d,⟨x,a,one_ne,y,⟨b,d⟩,one_ne,True.intro⟩,partner_ne d c,annihilate x y w⟩

/-- No assumption of projective closure is needed for the pair test. -/
theorem free_iff (R : Type) [Scalar R] (S : V n → Prop) :
    Free R S ↔ Compatible S := by
  constructor
  · intro h
    intro i j a b x y d c
    by_cases q : chain i j c = chain j i c
    · have v : Valid S [(i,(1:R)),(j,1)] := ⟨x,a,one_ne,y,⟨b,d⟩,one_ne,True.intro⟩
      exact False.elim (partner_ne (R:=R) d c (h 0 _ v (.inr (by intro e; cases e)) _
        (annihilate x y q) (i ⊹ c)))
    · revert q; cases chain i j c <;> cases chain j i c <;> decide
  · exact free_of_compatible

theorem free_absolute (R : Type) [Scalar R] (S : V n → Prop) :
    Free R (old S) ↔ Free R S := by
  exact (free_iff R _).trans ((absolute S).trans (free_iff R S).symm)

/-- All levels A_(k+3), with the scalar coordinate treated separately. -/
theorem free_cells (R : Type) [Scalar R] (k : Nat)
    (S : V (stage k) → Prop) [DecidablePred S] (cl : Closed S) :
    Free R S ↔ ∃ b : Block k, ∀ i, S i → carrier k b i :=
  (free_iff R S).trans (classification k S cl)

end SedenionPG32.CD
