import SedenionPG32.CDCore

/- A row is a prefix of high bits and a list of nonzero octonion labels.
   Two labels per row gives a hereditary triangle-free class. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive Passes

variable {k : Nat} {l : Level} {S T : V (stage k) → Prop} [DecidablePred S] [DecidablePred T]

def TwoRows : (k : Nat) → (S : V (stage k) → Prop) → [DecidablePred S] → Prop
  | 0, S, _ => Plain S ∧ setSize S ≤ 2
  | k+1, S, _ => TwoRows k (left S) ∧ TwoRows k (right S)

theorem twoRowsSub (h : TwoRows k S) (e : ∀ i, T i → S i) : TwoRows k T := by
  induction k with
  | zero =>
    rw [TwoRows] at h ⊢
    exact ⟨h.1.sub e,Nat.le_trans (countSub e) h.2⟩
  | succ k ih =>
    rw [TwoRows] at h ⊢
    exact ⟨ih h.1 (fun i => e (lo i)),ih h.2 (fun i => e (hi i))⟩

theorem twoRowsPlain (h : TwoRows k S) : Plain S := by
  induction k with
  | zero => rw [TwoRows] at h; exact h.1
  | succ k ih =>
    rw [TwoRows] at h
    intro i t
    change V (.next (stage k)) at i
    cases i with
    | lo i => exact lo_ne (ih h.1 _ t)
    | hi i => exact hi_ne _

theorem atMostTwo {P : V l → Prop} [DecidablePred P] (h : setSize P ≤ 2) : TriangleFree P := by
  intro i j t a b c x y w
  have r : minus P i j := ⟨b,fun e => antiDiag i ((show j=i from e) ▸ x)⟩
  have s : minus (minus P i) j t :=
    ⟨⟨c,fun e => antiDiag i ((show t=i from e) ▸ y)⟩,
      fun e => antiDiag j ((show t=j from e) ▸ w)⟩
  have e : setSize (minus (minus P i) j) ≤ 0 :=
    Nat.le_of_succ_le_succ (Nat.le_trans (oneLess r)
      (Nat.le_of_succ_le_succ (Nat.le_trans (oneLess a) h)))
  exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (oneLess s) e)

theorem crossLo {i j t : V (stage k)} (a : i ≠ z) (b : j ≠ z) (c : t ≠ z)
    (x : Anti (lo i) (lo j)) (y : Anti (lo i) (hi t)) (w : Anti (lo j) (hi t)) : False := by
  have r := (mixed_rigidity a c).mp y
  have s := (mixed_rigidity b c).mp w
  subst i; subst j
  exact antiDiag _ x

theorem crossHi {i j t : V (stage k)} (a : i ≠ z) (b : j ≠ z) (c : t ≠ z)
    (x : Anti (hi i) (hi j)) (y : Anti (lo t) (hi i)) (w : Anti (lo t) (hi j)) : False := by
  have r := (mixed_rigidity c a).mp y
  have s := (mixed_rigidity c b).mp w
  subst i; subst j
  exact antiDiag _ x

theorem twoRowsGraph (h : TwoRows k S) : TriangleFree S := by
  induction k with
  | zero => rw [TwoRows] at h; exact atMostTwo h.2
  | succ k ih =>
    rw [TwoRows] at h
    have p := twoRowsPlain h.1
    have q := twoRowsPlain h.2
    intro i j t a b c x y w
    change V (.next (stage k)) at i j t
    cases i <;> cases j <;> cases t
    · exact ih h.1 _ _ _ a b c (anti_lift.mp x) (anti_lift.mp y) (anti_lift.mp w)
    · exact crossLo (p _ a) (p _ b) (q _ c) x y w
    · exact crossLo (p _ a) (p _ c) (q _ b) y x w.symm
    · exact crossHi (q _ b) (q _ c) (p _ a) w x y
    · exact crossLo (p _ b) (p _ c) (q _ a) w x.symm y.symm
    · exact crossHi (q _ a) (q _ c) (p _ b) y x.symm w
    · exact crossHi (q _ a) (q _ b) (p _ c) x y.symm w.symm
    exact ih h.2 _ _ _ a b c ((Sparse.upperAnti (q _ a) (q _ b)).mp x)
      ((Sparse.upperAnti (q _ a) (q _ c)).mp y) ((Sparse.upperAnti (q _ b) (q _ c)).mp w)

theorem twoRowsSize (h : TwoRows k S) : setSize S + singles k S ≤ 2 * width k S := by
  induction k with
  | zero =>
    rw [TwoRows] at h
    rw [singles,width]
    by_cases a : Active S
    · unfold GL.bit; rw [ite_eq_left a]
      by_cases g : Many S
      · rw [ite_eq_left g]; exact h.2
      rw [ite_eq_right g]
      have v : setSize S ≤ 1 := by
        apply Adaptive.compare (hasSize S) (finSize 1) (fun _ => fz)
        intro i j _
        apply Subtype.ext
        by_cases e : i.val = j.val
        · exact e
        exact False.elim (g ⟨i.val,j.val,i.property,h.1 _ i.property,j.property,h.1 _ j.property,e⟩)
      exact Nat.succ_le_succ v
    have u : setSize S ≤ 0 := Adaptive.compare (hasSize S) (finSize 0)
      (fun i => False.elim (a ⟨i.val,i.property,h.1 _ i.property⟩))
      (fun i _ _ => False.elim (a ⟨i.val,i.property,h.1 _ i.property⟩))
    have w : GL.bit (Active S) = 0 := ite_eq_right a
    rw [w]
    split <;> exact u
  | succ k ih =>
    rw [TwoRows] at h
    have r := Nat.add_le_add (ih h.1) (ih h.2)
    rw [Nat.add_add_add_comm,← Nat.mul_add] at r
    have e : setSize S = setSize (left S) + setSize (right S) := rfl
    rw [e,singles]
    by_cases d : Active (left S) ∨ Active (right S)
    · rw [ite_eq_left d]; exact Nat.le_trans r (Nat.mul_le_mul_left 2 (branch (k:=k) S))
    have u : ¬Active S := by
      rintro ⟨i,t,v⟩
      exact twoRowsPlain h.2 _ (show S (hi z) from (rootOnly d t v) ▸ t) rfl
    rw [ite_eq_right d,show GL.bit (Active S) = 0 from ite_eq_right u]
    exact Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans r (Nat.mul_le_mul_left 2 (branch (k:=k) S)))

end SedenionPG32.CD.Ratio
