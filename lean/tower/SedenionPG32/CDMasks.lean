import SedenionPG32.CDCensus

namespace SedenionPG32.CD

/-- Bit i represents the imaginary unit e_i. Bit 0 is reserved. -/
def supported (n m : Nat) (i : V (level n)) : Prop := i = z ∨ ((m >>> index i) % 2 = 1)

def proper (n m : Nat) : Prop := 0 < m ∧ m % 2 = 0 ∧ m < (1 <<< (2^n))

/-- An executable specification. Time is exponential in n. A mask outside the
    dimension, an empty mask or one carrying the reserved bit is rejected. -/
def checkCell (n m : Nat) : Bool := by
  let P := proper n m ∧ Closed (supported n m) ∧ Compatible (supported n m)
  letI : Decidable P := by
    unfold P proper Compatible Closed Anti supported
    infer_instance
  exact decide P

theorem check_spec (R : Type) [Scalar R] (n m : Nat) :
    checkCell n m = true ↔ proper n m ∧ Closed (supported n m) ∧ Free R (supported n m) := by
  letI : Decidable (proper n m ∧ Closed (supported n m) ∧ Compatible (supported n m)) := by
    unfold proper Compatible Closed Anti supported
    infer_instance
  constructor
  · intro h
    have p : proper n m ∧ Closed (supported n m) ∧ Compatible (supported n m) := of_decide_eq_true h
    exact ⟨p.1,p.2.1,free_of_compatible p.2.2⟩
  · intro p
    exact decide_eq_true (show proper n m ∧ Closed (supported n m) ∧ Compatible (supported n m)
      from ⟨p.1,p.2.1,(free_iff R _).mp p.2.2⟩)

/-- The first vertical line crossing the six-bit boundary. -/
def up128 : Nat := 2^1 + 2^64 + 2^65

set_option maxHeartbeats 4000000 in
theorem boundary_new :
    checkCell 7 up128 = true ∧ checkCell 7 (2^1+2^66+2^67) = false ∧
    checkCell 6 up128 = false ∧ checkCell 4 0 = false ∧ checkCell 4 1 = false ∧
    checkCell 4 (2^1+2^2+2^4) = false := by decide +kernel

theorem vertical128 (R : Type) [Scalar R] : Free R (supported 7 up128) :=
  ((check_spec R _ _).mp boundary_new.1).2.2

end SedenionPG32.CD
