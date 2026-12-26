import SedenionPG32.SparseCover

namespace SedenionPG32.CD.Sparse

/-- Count nonempty supports. The base mask has seven available bits.
    At the next stage, the generator alone contributes one code.
    Every nonempty body can also include the generator. -/
def tally : Nat → Nat
  | 0 => 127
  | k+1 =>
    let b := tally k + (tally k + (2^(k+3)-1))
    1 + (b+b)

/-- Size is a bijective numbering, not a bound. -/
theorem number (k : Nat) : Size (Code k) (tally k) := by
  induction k with
  | zero => exact punctured 4
  | succ k ih =>
    have b := ih.sum (ih.sum (punctured k))
    exact (count_blocks 0).sum (b.sum b)

theorem four (a : Nat) : 4 * a = (a+a)+(a+a) := by
  rw [Nat.mul_comm]
  change a*(2+2) = _
  rw [Nat.mul_add, Nat.mul_two]

theorem diamond (a b : Nat) : (a+b)+(a+b) = (a+a)+(b+b) := by
  rw [← Nat.add_assoc (a+b) a b, Nat.add_right_comm a b a, Nat.add_assoc]

theorem pad (a : Nat) : 1+(a+a)+1 = (a+1)+(a+1) := by
  rw [Nat.add_comm 1 (a+a), ← Nat.add_assoc (a+1) a 1, Nat.add_right_comm a 1 a]

theorem recStep (k : Nat) : tally (k+1) + 1 = 4 * tally k + 2^(k+3+1) := by
  have h : tally k + (tally k + (2^(k+3)-1)) + 1 =
      (tally k+tally k) + 2^(k+3) := by
    rw [← Nat.add_assoc, Nat.add_assoc _ (2^(k+3)-1) 1, restore (Nat.two_pow_pos _)]
  rw [tally, pad, h, diamond, four, dbl (k+3)]

theorem shift (k : Nat) :
    (tally (k+1) + 2^(k+3+1)) + 1 = 4 * (tally k + 2^(k+3)) := by
  rw [Nat.add_right_comm, recStep, Nat.add_assoc, Nat.mul_add, dbl (k+3), four (2^(k+3))]

theorem timesFour (a b : Nat) : a * (4*b) = 4 * (a*b) := by
  rw [four, four, Nat.mul_add, Nat.mul_add]

/-- Closed form in natural numbers, with no truncated division. -/
theorem formula (k : Nat) : 3 * (tally k + 2^(k+3)) = 404 * 4^k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    apply unadd _ _ 3
    change 3 * (tally (k+1) + 2^(k+3+1)) + 3 = 404 * 4^(k+1) + 1 + 3
    rw [← Nat.mul_succ, Nat.succ_eq_add_one (tally (k+1) + 2^(k+3+1)), shift k, timesFour, ih, Nat.mul_add 4 _ 1, Nat.pow_succ,
      Nat.mul_comm (4^k) 4, timesFour, Nat.add_assoc _ 1 3]

theorem smallCounts :
    tally 0 = 127 ∧ tally 1 = 523 ∧ tally 2 = 2123 ∧ tally 3 = 8555 ∧
    tally 4 = 34347 ∧ tally 1 - cells 1 = 493 := by decide +kernel

end SedenionPG32.CD.Sparse
