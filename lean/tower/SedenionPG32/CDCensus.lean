import SedenionPG32.CDCodes

namespace SedenionPG32.CD

/-- Number of codes coming from the recursive disjoint union, before simplification. -/
def cells : Nat → Nat
  | 0 => 15
  | k+1 => cells k + (2^(k+3) + (2^(k+3)-1))

theorem count_cells (k : Nat) : Size (Cell k) (cells k) := by
  induction k with
  | zero =>
    exact ⟨@Fin.val 15, fun i => i.isLt, fun _ _ h => Fin.ext h, fun i h => ⟨⟨i,h⟩,rfl⟩⟩
  | succ k ih => exact ih.sum ((stage_size k).sum (punctured k))

theorem dbl (n : Nat) : 2^(n+1) = 2^n + 2^n := by rw [Nat.pow_succ, Nat.mul_two]

theorem erase_right (a : Nat) : ∀ b : Nat, a+b-b = a
  | 0 => rfl
  | b+1 => (Nat.succ_sub_succ _ _).trans (erase_right a b)

theorem restore {a b : Nat} (h : b ≤ a) : a-b+b = a := by
  obtain ⟨k,e⟩ := Nat.le.dest h
  rw [← e, Nat.add_comm b k, erase_right]

theorem plus_step (a n b : Nat) (hb : 0 < b) : a+(b-1)+(n+1) = (a+n)+b := by
  rw [← Nat.add_assoc _ n 1, Nat.add_right_comm a (b-1) n, Nat.add_assoc _ (b-1) 1,
      restore hb]

theorem pred_dbl (n : Nat) : 2^n + (2^n-1) = 2^(n+1)-1 := by
  apply Eq.symm
  rw [dbl]
  have e : 2^n + (2^n-1) + 1 = 2^n + 2^n := by
    rw [Nat.add_assoc, restore (Nat.two_pow_pos n)]
  exact (congrArg (· - 1) e.symm).trans (erase_right _ _)

theorem block_invariant (k : Nat) : blocks k + 4 + (k+3) = 2^(k+3) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change blocks k + (2^(k+3)-1) + 4 + (k+3+1) = 2^(k+3+1)
    rw [Nat.add_right_comm (blocks k) _ 4, plus_step _ _ _ (Nat.two_pow_pos _), ih, dbl (k+3)]

theorem cell_invariant (k : Nat) : cells k + (k+3) = 2^(k+3+1) + 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change cells k + (2^(k+3) + (2^(k+3)-1)) + (k+3+1) = 2^(k+3+1+1) + 2
    rw [pred_dbl, plus_step _ _ _ (Nat.two_pow_pos _), ih, Nat.add_right_comm _ 2, dbl (k+3+1)]

theorem block_formula (k : Nat) : blocks k = 2^(k+3) - (k+3) - 4 := by
  rw [← block_invariant, erase_right, erase_right]

theorem cell_formula (k : Nat) : cells k = 2^(k+3+1) - (k+3) + 2 := by
  have h : k+3 ≤ 2^(k+3+1) := Nat.le_trans (Nat.le_succ _) (Nat.le_of_lt Nat.lt_two_pow_self)
  have p : (2^(k+3+1) - (k+3) + 2) + (k+3) = cells k + (k+3) := by
    rw [Nat.add_right_comm _ 2, restore h, cell_invariant]
  exact ((congrArg (· - (k+3)) p).trans (erase_right _ _)).symm.trans (erase_right _ _)

/-- These are cardinalities of bijective codes, not just equalities of numerical expressions.
    cell_sound, unique_cell, block_maximal, maximal_code and antichain identify the objects. -/
theorem census (k : Nat) :
    Size (Cell k) (2^(k+3+1) - (k+3) + 2) ∧ Size (Block k) (2^(k+3) - (k+3) - 4) := by
  rw [← cell_formula, ← block_formula]
  exact ⟨count_cells k,count_blocks k⟩

/-- A doubling adds a new point for each old index and a vertical line for each
    nonzero old index, with no other active free cells. -/
theorem growth (k : Nat) :
    cells (k+1) = cells k + (2^(k+3+1)-1) ∧
    blocks (k+1) = blocks k + (2^(k+3)-1) := by
  constructor
  · rw [cells, pred_dbl]
  · rfl

end SedenionPG32.CD
