import SedenionPG32.SparseTheorem
-- Recursive index families reduce across stages during elaboration.
set_option backward.isDefEq.respectTransparency false

namespace SedenionPG32.CD.Sparse.Action
open GL (Slice sum_slice)

def baseAmount (m : Nat) := if m = 1 then 1 else if m = 7 then 4 else 2
def extra (m k : Nat) := if m = 1 then 2^k - 1 else if m = 7 then 2^k else 0
def countSize (m : Nat) : Nat → Nat
  | 0 => baseAmount m
  | k+1 =>
    let b := countSize m k + (countSize m k + extra m k)
    (if m = 1 then 1 else 0) + (b+b)

def slot (a : Fin 9) : Nat := tableAt [0,0,1,0,1,2,1,3,0] a.val 0

attribute [local instance high] GL.exFin
theorem base_dist (m : Nat) (d : Allowed m) :
    Size (Slice seedWidth m) (baseAmount m) := by
  have bound : ∀ a : Fin 9, seedWidth a = m → slot a < baseAmount m := by
    rcases d with e|e|e|e <;> subst m <;> decide +kernel
  have inj : ∀ a b : Fin 9, seedWidth a = m → seedWidth b = m → slot a = slot b → a = b := by
    rcases d with e|e|e|e <;> subst m <;> decide +kernel
  have e : ∀ i : Fin (baseAmount m), ∃ a : Fin 9, seedWidth a = m ∧ slot a = i.val := by
    rcases d with e|e|e|e <;> subst m <;> decide +kernel
  refine ⟨fun a => slot a.val,fun a => bound _ a.property,fun a b t =>
    Subtype.ext (inj _ _ a.property b.property t),?_⟩
  intro i h; obtain ⟨a,p,t⟩ := e ⟨i,h⟩; exact ⟨⟨a,p⟩,t⟩

theorem nz_dist (m k : Nat) (d : Allowed m) :
    Size (Slice (GL.nzWidth k) m) (extra m k) := by
  rcases d with e|e|e|e <;> subst m
  · exact GL.nz_one k
  · exact GL.nz_seven k
  · have no : ∀ x : Slice (GL.nzWidth k) 21, False := by
      intro x
      have w : GL.nzWidth k x.val = 1 ∨ GL.nzWidth k x.val = 7 :=
        GL.one_seven (k+1) (.inr (.inr x.val))
      rw [x.property] at w; revert w; decide
    exact ⟨fun _ => 0,fun x => False.elim (no x),fun x _ _ => False.elim (no x),
      fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  · have no : ∀ x : Slice (GL.nzWidth k) 28, False := by
      intro x
      have w : GL.nzWidth k x.val = 1 ∨ GL.nzWidth k x.val = 7 :=
        GL.one_seven (k+1) (.inr (.inr x.val))
      rw [x.property] at w; revert w; decide
    exact ⟨fun _ => 0,fun x => False.elim (no x),fun x _ _ => False.elim (no x),
      fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem slice_change {X : Type} {f g : X → Nat} {m n : Nat} (h : Size (Slice f m) n)
    (p : ∀ x, g x = f x) : Size (Slice g m) n :=
  h.via (fun x => ⟨x.val,(p x.val).symm.trans x.property⟩)
    (fun _ _ e => Subtype.ext (congrArg (fun t : Slice f m => t.val) e))
    (fun x => ⟨⟨x.val,(p x.val).trans x.property⟩,rfl⟩)

theorem distribution (k m : Nat) (d : Allowed m) :
    Size (Slice (width k) m) (countSize m k) := by
  induction k with
  | zero => exact base_dist m d
  | succ k ih =>
    let b := countSize m k + (countSize m k + extra m k)
    have h : Size (Slice (branchWidth (k:=k)) m) b := by
      apply sum_slice ih
      exact sum_slice ih (nz_dist m k d)
    have a : Size (Slice (fun _ : Unit => 1) m) (if m = 1 then 1 else 0) := by
      have f := GL.bit_count (1 = m)
      by_cases u : m = 1
      · subst m; exact f
      · rw [ite_eq_right u]
        unfold GL.bit at f; rw [ite_eq_right (Ne.symm u)] at f; exact f
    apply sum_slice a
    apply sum_slice
    · apply slice_change h; intro q; rcases q with x|x|x <;> rfl
    · apply slice_change h; intro q; rcases q with x|x|x <;> rfl

theorem hist1 (k : Nat) : 3 * (countSize 1 k + 2^k) = 5 * 4^k + 1 := by
  have step : ∀ j, countSize 1 (j+1) + 1 = 4 * countSize 1 j + 2^(j+1) := by
    intro j
    have h : countSize 1 j + (countSize 1 j + (2^j-1)) + 1 =
        (countSize 1 j+countSize 1 j) + 2^j := by
      rw [← Nat.add_assoc, Nat.add_assoc _ (2^j-1) 1, restore (Nat.two_pow_pos _)]
    change 1+((countSize 1 j+(countSize 1 j+(2^j-1)))+(countSize 1 j+(countSize 1 j+(2^j-1))))+1 = _
    rw [pad,h,diamond,four,dbl]
  have shift1 : ∀ j, countSize 1 (j+1) + 2^(j+1) + 1 = 4 * (countSize 1 j + 2^j) := by
    intro j; rw [Nat.add_right_comm,step,Nat.add_assoc,Nat.mul_add,dbl,four (2^j)]
  induction k with
  | zero => rfl
  | succ k ih =>
    apply unadd _ _ 3
    rw [← Nat.mul_succ,Nat.succ_eq_add_one (countSize 1 (k+1) + 2^(k+1)),shift1,timesFour,ih,
      Nat.mul_add 4 _ 1,Nat.pow_succ,Nat.mul_comm (4^k) 4,timesFour,Nat.add_assoc _ 1 3]

theorem hist7 (k : Nat) : countSize 7 k + 2^k = 5 * 4^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let a := countSize 7 k
    change 0+((a+(a+2^k))+(a+(a+2^k)))+2^(k+1) = _
    rw [Nat.zero_add,← Nat.add_assoc a a,diamond,← four,Nat.add_assoc,dbl,← four,← Nat.mul_add,
        show a+2^k=5*4^k from ih, Nat.pow_succ,Nat.mul_comm (4^k) 4,timesFour]

theorem histLarge (k m : Nat) (d : m = 21 ∨ m = 28) : countSize m k = 2 * 4^k := by
  induction k with
  | zero => rcases d with e|e <;> subst m <;> rfl
  | succ k ih =>
    have a : extra m k = 0 := by rcases d with e|e <;> subst m <;> rfl
    have b : m ≠ 1 := by rcases d with e|e <;> subst m <;> decide
    rw [countSize,ite_eq_right b,a,Nat.zero_add,Nat.add_zero,← four,ih,Nat.pow_succ,
      Nat.mul_comm (4^k) 4,timesFour]

end SedenionPG32.CD.Sparse.Action
