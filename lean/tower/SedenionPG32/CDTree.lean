import SedenionPG32.AdaptiveResults

/- A tree budget for any prescribed set, including every new generator.
   Every compatible sibling pair has equal nonzero projections. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive

variable {k m n : Nat} {l : Level}

def left (S : V (.next l) → Prop) (i : V l) := S (lo i)
def right (S : V (.next l) → Prop) (i : V l) := S (hi i)

instance leftDec (S : V (.next l) → Prop) [d : DecidablePred S] :
    DecidablePred (left S) := fun i => d (lo i)
instance rightDec (S : V (.next l) → Prop) [d : DecidablePred S] :
    DecidablePred (right S) := fun i => d (hi i)
instance activeDec (S : V l → Prop) [DecidablePred S] : Decidable (Active S) := by
  unfold Active; infer_instance

/-- An occupied node with no occupied children costs one. The local
    generator rides in a child class whenever such a class exists. -/
def width : (k : Nat) → (S : V (stage k) → Prop) → [DecidablePred S] → Nat
  | 0, S, _ => GL.bit (Active S)
  | k+1, S, _ =>
    if Active (left S) ∨ Active (right S) then
      width k (left S) + width k (right S)
    else GL.bit (Active S)

theorem bitPos {p : Prop} [Decidable p] (h : p) : 0 < GL.bit p := by
  unfold GL.bit; rw [ite_eq_left h]; exact Nat.zero_lt_succ _

theorem widthPos {S : V (stage k) → Prop} [DecidablePred S] (a : Active S) :
    0 < width k S := by
  induction k with
  | zero => exact bitPos a
  | succ k ih =>
    rw [width]
    by_cases d : Active (left S) ∨ Active (right S)
    · rw [ite_eq_left d]
      exact d.elim (fun x => Nat.lt_of_lt_of_le (ih x) (Nat.le_add_right _ _))
        (fun x => Nat.lt_of_lt_of_le (ih x) (Nat.le_add_left _ _))
    rw [ite_eq_right d]; exact bitPos a

theorem coverOne (S : V l → Prop) [DecidablePred S] (c : Compatible S) :
    Covered S (GL.bit (Active S)) := by
  by_cases a : Active S
  · unfold GL.bit; rw [ite_eq_left a]
    exact ⟨Fin 1,finSize _,fun _ => S,fun _ => Real.sufficient S c,fun _ h _ => ⟨fz,h⟩⟩
  unfold GL.bit; rw [ite_eq_right a]
  exact ⟨Fin 0,finSize _,fun _ => S,fun _ => Real.sufficient S c,
    fun i h u => False.elim (a ⟨i,h,u⟩)⟩

theorem rootOnly {S : V (.next l) → Prop} (h : ¬(Active (left S) ∨ Active (right S)))
    {i : V (.next l)} (a : S i) (u : i ≠ z) : i = hi z := by
  cases i with
  | lo i => exact False.elim (h (.inl ⟨i,a,fun e => u (congrArg lo e)⟩))
  | hi i =>
    by_cases e : i = z
    · exact congrArg hi e
    exact False.elim (h (.inr ⟨i,a,e⟩))

theorem cutLeft {x y z : Nat} (p : x+y ≤ x+z) : y ≤ z := by
  induction x with
  | zero => rw [Nat.zero_add,Nat.zero_add] at p; exact p
  | succ x ih =>
    rw [Nat.succ_add,Nat.succ_add] at p
    exact ih (Nat.le_of_succ_le_succ p)

theorem cancel {x y z : Nat} (p : x+y = x+z) : y = z :=
  Nat.le_antisymm (cutLeft (Nat.le_of_eq p)) (cutLeft (Nat.le_of_eq p.symm))

theorem joinCover {S : V (.next (stage k)) → Prop} [DecidablePred S]
    (p : Covered (left S) m) (q : Covered (right S) n) (pos : 0 < m+n) :
    Covered S (m+n) := by
  obtain ⟨f,a⟩ := labelCover p
  obtain ⟨g,b⟩ := labelCover q
  let F : V (.next (stage k)) → Nat := fun
    | lo i => f i
    | hi i => if i = z then 0 else m + g i
  refine legalCover (f:=F) ?_
  have bounds (i) (h : required S i) : F i < m+n := by
    obtain ⟨r,u⟩ := h
    cases i with
    | lo i =>
      exact Nat.lt_of_lt_of_le (a i ⟨r,fun e => u (congrArg lo e)⟩).1
        (Nat.le_add_right _ _)
    | hi i =>
      by_cases e : i = z
      · subst i; change (if z = (z : V (stage k)) then 0 else m+g z) < _; rw [ite_eq_left rfl]; exact pos
      change (if i = z then 0 else m + g i) < _
      rw [ite_eq_right e]; exact Nat.add_lt_add_left (b i ⟨r,e⟩).1 m
  intro i h
  refine ⟨bounds i h,?_⟩
  have cross (i j) (ai : S (lo i)) (u : lo i ≠ z) (eq : F (lo i) = F (hi j)) :
      Anti (lo i) (hi j) := by
    have t : i ≠ z := fun e => u (congrArg lo e)
    by_cases w : j = z
    · subst j; exact vertical_base t
    change f i = if j = z then 0 else m + g j at eq
    rw [ite_eq_right w] at eq
    exact False.elim (Nat.not_le_of_gt (a i ⟨ai,t⟩).1
      (eq.symm ▸ Nat.le_add_right m (g j)))
  intro j v e d
  obtain ⟨ai,u⟩ := h
  obtain ⟨aj,w⟩ := v
  cases i with
  | lo i =>
    cases j with
    | lo j =>
      exact anti_lift.mpr ((a i ⟨ai,fun r => u (congrArg lo r)⟩).2 j
        ⟨aj,fun r => w (congrArg lo r)⟩ e (fun t => d (congrArg lo t)))
    | hi j => exact cross i j ai u e
  | hi i =>
    cases j with
    | lo j => exact (cross j i aj w e.symm).symm
    | hi j =>
      have ne : i ≠ j := fun t => d (congrArg hi t)
      by_cases r : i = z
      · subst i; exact vertical_top (Ne.symm ne)
      by_cases s : j = z
      · subst j; exact (vertical_top ne).symm
      change (if i = z then 0 else m+g i) = (if j = z then 0 else m+g j) at e
      rw [ite_eq_right r,ite_eq_right s] at e
      exact (Sparse.upperAnti r s).mpr ((b i ⟨ai,r⟩).2 j ⟨aj,s⟩
        (cancel e) ne)

theorem treeCover (k : Nat) (S : V (stage k) → Prop) [DecidablePred S] :
    Covered S (width k S) := by
  induction k with
  | zero => exact coverOne S (compatible_mono (fun _ _ => True.intro) octonions)
  | succ k ih =>
    rw [width]
    by_cases a : Active (left S) ∨ Active (right S)
    · rw [ite_eq_left a]
      apply joinCover (ih (left S)) (ih (right S))
      exact a.elim (fun x => Nat.lt_of_lt_of_le (widthPos x) (Nat.le_add_right _ _))
        (fun x => Nat.lt_of_lt_of_le (widthPos x) (Nat.le_add_left _ _))
    rw [ite_eq_right a]
    exact coverOne S (fun _ _ x y u v d =>
      False.elim (d ((rootOnly a x u).trans (rootOnly a y v).symm)))

end SedenionPG32.CD.Ratio
