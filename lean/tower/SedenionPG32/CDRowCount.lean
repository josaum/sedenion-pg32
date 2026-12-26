import SedenionPG32.CDOddCycle

/- Count any selection of vertices row by row. An independent subset of
   the seven-cycle has size at most three. Its complement has size at
   least four. The finite check below is over the 128 Boolean masks only. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Adaptive
open V Passes
variable {r : Nat} {l : Level}

def slot (i : Nat) : Slot := if h : i < 7 then ⟨i,h⟩ else fz

def weight (p : Slot → Bool) :=
  vSum (fun a : A => GL.bit (index a < 7 ∧ p (slot (index a)) = true))

theorem fit : ∀ i : Slot, index (GL.vec i.val) = i.val := by decide +kernel

theorem rowSize (p : Slot → Bool) : Size {i : Slot // p i = true} (weight p) := by
  let P := fun a : A => index a < 7 ∧ p (slot (index a)) = true
  have u := dependent_count (fun a => GL.Mark (P a)) (fun a => GL.bit (P a))
    (fun _ => GL.bit_count _)
  have e : ∀ i : Slot, slot i.val = i := by
    intro i; unfold slot; rw [dite_eq_left i.isLt]
  have h : ∀ i : {i : Slot // p i = true}, P (GL.vec i.val.val) := by
    intro i; unfold P; rw [fit i.val,e]; exact ⟨i.val.isLt,i.property⟩
  apply u.via (fun i => ⟨GL.vec i.val.val,(),h i⟩)
  · intro i j q
    have v : GL.vec i.val.val = GL.vec j.val.val := congrArg Sigma.fst q
    exact Subtype.ext (Fin.ext ((fit i.val).symm.trans ((congrArg index v).trans (fit j.val))))
  · rintro ⟨a,⟨x,c,b⟩⟩
    have v : GL.vec (slot (index a)).val = a := by
      apply (index_numbers _).inj
      rw [fit,slot,dite_eq_left c]
    refine ⟨⟨slot (index a),b⟩,?_⟩
    cases x
    have eq : ∀ (x y : A) (s : P x) (t : P y), x = y →
        (⟨x,(),s⟩ : Σ a, GL.Mark (P a)) = ⟨y,(),t⟩ := by
      intro x y s t e; subst y; rfl
    exact eq _ _ _ _ v

def flags (a b c d e f g : Bool) (i : Slot) : Bool :=
  tableAt [a,b,c,d,e,f,g] i.val false

def Apart (p : Slot → Bool) : Prop :=
  ∀ i j, p i = true → p j = true → ¬ Near i j

def opposite (p : Slot → Bool) (i : Slot) := !(p i)

theorem masks : ∀ a b c d e f g, let p := flags a b c d e f g
    Apart p → weight p ≤ 3 ∧ 4 ≤ weight (opposite p) := by
  unfold Apart
  decide +kernel

theorem weightEq {p q : Slot → Bool} (h : ∀ i, p i = q i) : weight p = weight q := by
  apply Sparse.Action.sum_eq
  intro i
  unfold GL.bit
  by_cases k : index i < 7 ∧ p (slot (index i)) = true
  · exact (ite_eq_left k).trans (ite_eq_left ⟨k.1,(h _).symm.trans k.2⟩).symm
  exact (ite_eq_right k).trans (ite_eq_right (fun v => k ⟨v.1,(h _).trans v.2⟩)).symm

theorem seven (p : Slot → Bool) (h : Apart p) :
    weight p ≤ 3 ∧ 4 ≤ weight (opposite p) := by
  let q := flags (p (slot 0)) (p (slot 1)) (p (slot 2)) (p (slot 3))
    (p (slot 4)) (p (slot 5)) (p (slot 6))
  have cases7 : ∀ i : Slot, i = slot 0 ∨ i = slot 1 ∨ i = slot 2 ∨ i = slot 3 ∨
      i = slot 4 ∨ i = slot 5 ∨ i = slot 6 := by decide +kernel
  have e : ∀ i, p i = q i := by
    intro i; rcases cases7 i with g|g|g|g|g|g|g <;> subst i <;> rfl
  have a : Apart q := fun i j x y => h i j ((e i).trans x) ((e j).trans y)
  rw [weightEq e,weightEq (p:=opposite p) (q:=opposite q) (fun i => congrArg Bool.not (e i))]
  exact masks _ _ _ _ _ _ _ a

abbrev Rows (r : Nat) (p : Tag r → Slot → Bool) := Σ t, {i : Slot // p t i = true}

theorem rows (p : Tag r → Slot → Bool) :
    Size (Rows r p) (vSum (fun t => weight (p t))) :=
  dependent_count (fun t => {i : Slot // p t i = true}) _ (fun t => rowSize (p t))

theorem sumLe {f g : V l → Nat} (h : ∀ i, f i ≤ g i) : vSum f ≤ vSum g := by
  induction l with
  | base => exact h pt
  | next l ih =>
    exact Nat.add_le_add
      (ih (f:=fun i => f (lo i)) (g:=fun i => g (lo i)) (fun i => h _))
      (ih (f:=fun i => f (hi i)) (g:=fun i => g (hi i)) (fun i => h _))

theorem uniform (r a : Nat) : vSum (fun _ : Tag r => a) = a * 2^r := by
  induction r with
  | zero => exact (Nat.mul_one _).symm
  | succ r ih =>
    rw [dbl,Nat.mul_add]
    exact congrArg (fun i => i+i) ih

theorem rowInj {X : Type} {p : Tag r → Slot → Bool} {f : Tag r → Slot → X}
    (h : ∀ t u i j, p t i = true → p u j = true → f t i = f u j → t = u ∧ i = j)
    (x y : Rows r p) (e : f x.1 x.2.val = f y.1 y.2.val) : x = y := by
  obtain ⟨t,i,a⟩ := x
  obtain ⟨u,j,b⟩ := y
  obtain ⟨g,k⟩ := h t u i j a b e
  subst u; subst j; rfl

theorem demandSize (r : Nat) : Size {x // demand r x} (7 * 2^r) := by
  let p := fun (_ : Tag r) (_ : Slot) => true
  have h := rows p
  have a : weight (fun _ => true) = 7 := by decide +kernel
  have s : Size (Rows r p) (7 * 2^r) := by
    have e : ∀ t, weight (p t) = 7 := fun _ => a
    rw [Sparse.Action.sum_eq e,uniform] at h; exact h
  have inv : ∀ x : {x // demand r x}, ∃ y : Rows r p, node r y.1 y.2.val = x.val := by
    intro x; obtain ⟨t,i,e⟩ := x.property
    exact ⟨⟨t,i,rfl⟩,e⟩
  have pick : ∃ g : V (stage (2+r)) → Rows r p,
      ∀ x, demand r x → node r (g x).1 (g x).2.val = x := by
    refine select_finite (fun x (y : Rows r p) => demand r x → node r y.1 y.2.val = x) ?_
    intro x
    by_cases e : demand r x
    · obtain ⟨y,d⟩ := inv ⟨x,e⟩; exact ⟨y,fun _ => d⟩
    exact ⟨⟨z,fz,rfl⟩,fun d => False.elim (e d)⟩
  obtain ⟨g,b⟩ := pick
  apply s.via (fun x => g x.val)
  · intro i j e
    exact Subtype.ext ((b i.val i.property).symm.trans
      ((congrArg (fun y : Rows r p => node r y.1 y.2.val) e).trans (b j.val j.property)))
  intro y
  refine ⟨⟨_,member y.1 y.2.val⟩,?_⟩
  exact rowInj (p:=p) (f:=node r) (fun t u i j _ _ => unique t u i j)
    _ y (b _ (member y.1 y.2.val))

end SedenionPG32.CD.Adaptive
