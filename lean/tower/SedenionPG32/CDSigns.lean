/- Recursive signed basis of the real Cayley–Dickson convention
   (a,b)(c,d) = (ac - d* b, da + bc*). No fixed-width XOR. -/
namespace SedenionPG32.CD

/-- A level is a chain of doublings from the scalar algebra. -/
inductive Level where
  | base
  | next (l : Level)
  deriving Repr

def level : Nat → Level
  | 0 => .base
  | n+1 => .next (level n)

inductive V : Level → Type where
  | pt : V .base
  | lo {n} : V n → V (.next n)
  | hi {n} : V n → V (.next n)
  deriving DecidableEq, Repr

open V
variable {n : Level}

def z : {n : Level} → V n
  | .base => pt
  | .next _ => lo z

def add : {n : Level} → V n → V n → V n
  | _, pt, pt => pt
  | _, lo i, lo j | _, hi i, hi j => lo (add i j)
  | _, lo i, hi j | _, hi i, lo j => hi (add i j)

infixl:65 " ⊹ " => SedenionPG32.CD.add

/-- Sign bit of conjugation. False denotes +1, true denotes -1. -/
def bar : {n : Level} → V n → Bool
  | _, pt => false
  | _, lo i => bar i
  | _, hi _ => true

def s : {n : Level} → V n → V n → Bool
  | _, pt, pt => false
  | _, lo i, lo j => s i j
  | _, lo i, hi j => s j i
  | _, hi i, lo j => bar j ^^ s i j
  | _, hi i, hi j => (!bar j) ^^ s j i

theorem comm (i j : V n) : i ⊹ j = j ⊹ i := by
  induction i with
  | pt => cases j; rfl
  | lo i ih | hi i ih => cases j <;> simp only [add] <;> first | exact congrArg lo (ih _) | exact congrArg hi (ih _)

theorem cancel (i j : V n) : i ⊹ (i ⊹ j) = j := by
  induction i with
  | pt => cases j; rfl
  | lo i ih | hi i ih => cases j <;> first | exact congrArg lo (ih _) | exact congrArg hi (ih _)

theorem add_z (i : V n) : i ⊹ z = i := by
  induction i with
  | pt => rfl
  | lo i ih | hi i ih => first | exact congrArg lo ih | exact congrArg hi ih

theorem z_add (i : V n) : z ⊹ i = i := (comm _ _).trans (add_z i)

theorem self_add (i : V n) : i ⊹ i = z := by
  have h := cancel i z
  rw [add_z] at h
  exact h

theorem assoc (i j k : V n) : (i ⊹ j) ⊹ k = i ⊹ (j ⊹ k) := by
  induction i with
  | pt => cases j; cases k; rfl
  | lo i ih | hi i ih => cases j <;> cases k <;> first | exact congrArg lo (ih _ _) | exact congrArg hi (ih _ _)

theorem swap (i j k : V n) : i ⊹ (j ⊹ k) = j ⊹ (i ⊹ k) := by
  rw [← assoc, comm i j, assoc]

theorem sum_ne {i j : V n} (h : i ≠ j) : i ⊹ j ≠ z := by
  intro e
  apply h
  have e' := cancel i j
  rw [e, add_z] at e'
  exact e'

theorem hi_ne (i : V n) : hi i ≠ z := by intro h; cases h
theorem lo_ne {i : V n} (h : i ≠ z) : lo i ≠ z := fun e => h (lo.inj e)

theorem bar_z : bar (@z n) = false := by
  induction n with
  | base => rfl
  | next _ ih => exact ih

theorem imag {i : V n} (h : i ≠ z) : bar i = true := by
  induction i with
  | pt => exact False.elim (h rfl)
  | lo i ih => exact ih (fun e => h (congrArg lo e))
  | hi => rfl

theorem unitL (i : V n) : s z i = false := by
  suffices s z i = false ∧ s i z = false from this.1
  induction i with
  | pt => exact ⟨rfl, rfl⟩
  | lo i ih => exact ih
  | @hi n i ih => exact ⟨ih.2, by change (bar (@z n) ^^ s i z) = false; rw [ih.2, Bool.xor_false, bar_z]⟩

theorem unitR (i : V n) : s i z = false := unitL (hi i)

theorem square (i : V n) : s i i = bar i := by
  induction i with
  | pt => rfl
  | lo i ih => exact ih
  | hi i ih =>
    simp only [s, bar, ih, Bool.not_xor, Bool.xor_self]
    rfl

/-- Conjugating a product reverses the order of its factors. -/
theorem reverse (i j : V n) :
    s j i = (bar i ^^ bar j ^^ bar (i ⊹ j) ^^ s i j) := by
  induction i with
  | pt => cases j; rfl
  | lo i ih =>
    cases j with
    | lo j => exact ih j
    | hi j =>
      simp only [s, bar, add]
      cases bar i <;> cases s j i <;> rfl
  | hi i ih =>
    cases j with
    | lo j =>
      simp only [s, bar, add]
      cases bar j <;> cases s i j <;> rfl
    | hi j =>
      simp only [s, bar, add]
      rw [ih j]
      cases bar i <;> cases bar j <;> cases bar (i ⊹ j) <;> cases s i j <;> rfl

theorem skew {i j : V n} (a : i ≠ z) (b : j ≠ z) (c : i ≠ j) :
    s j i = !s i j := by
  rw [reverse i j, imag a, imag b, imag (sum_ne c)]
  cases s i j <;> rfl

/-- Both signed permutations square to conjugation sign. -/
theorem adj (i j : V n) :
    s i (i ⊹ j) = (bar i ^^ s i j) ∧ s (i ⊹ j) i = (bar i ^^ s j i) := by
  induction i with
  | pt => cases j; exact ⟨rfl,rfl⟩
  | lo i ih =>
    cases j with
    | lo j => exact ih j
    | hi j =>
      constructor
      · exact (ih j).2
      · change (bar i ^^ s (i ⊹ j) i) = (bar i ^^ (bar i ^^ s j i))
        rw [(ih j).2]
  | hi i ih =>
    cases j with
    | lo j =>
      simp only [s, add, bar, (ih j).1, (ih j).2]
      rw [reverse i j]
      cases bar i <;> cases bar j <;> cases bar (i ⊹ j) <;> cases s i j <;> exact ⟨rfl,rfl⟩
    | hi j =>
      simp only [s, add, bar, (ih j).1]
      rw [reverse i j]
      cases bar i <;> cases bar j <;> cases bar (i ⊹ j) <;> cases s i j <;> exact ⟨rfl,rfl⟩

end SedenionPG32.CD
