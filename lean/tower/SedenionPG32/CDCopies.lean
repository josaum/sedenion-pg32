import SedenionPG32.CDDetect

/- An induced union of r heptagons forces four distinct cover classes
   per copy. There is no restriction on the other vertices of the demand. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive Passes

variable {k n m : Nat} {S : V (stage k) → Prop} [DecidablePred S]

variable {l : Level} {P Q R : V l → Prop} {r s : Nat}

def Copies (P : V l → Prop) (r : Nat) :=
  ∃ f : Fin r → Slot → V l, (∀ t i, P (f t i)) ∧
    (∀ t u i j, f t i = f u j → t=u ∧ i=j) ∧
    (∀ t u i j, Anti (f t i) (f u j) ↔ t=u ∧ Near i j)

theorem copiesSub (e : ∀ i, Q i → P i) (q : Copies Q r) : Copies P r := by
  obtain ⟨f,a,b,c⟩ := q
  exact ⟨f,fun t i => e _ (a t i),b,c⟩

theorem noCopies (P : V l → Prop) : Copies P 0 :=
  ⟨fun _ _ => z,fun i => False.elim (Nat.not_lt_zero _ i.isLt),
    fun i => False.elim (Nat.not_lt_zero _ i.isLt),
    fun i => False.elim (Nat.not_lt_zero _ i.isLt)⟩

theorem oneCopy (u : SevenCycle P) : Copies P 1 := by
  obtain ⟨f,a,b,c⟩ := u
  have h : ∀ i j : Fin 1, i = j := by decide +kernel
  exact ⟨fun _ => f,fun _ => a,fun t v i j q => ⟨h t v,b i j q⟩,
    fun t v i j => ⟨fun e => ⟨h t v,(c i j).mp e⟩,fun e => (c i j).mpr e.2⟩⟩

theorem joinCopies (h : ∀ i, R i ↔ P i ∨ Q i) (d : Separated P Q)
    (a : Copies P r) (b : Copies Q s) : Copies R (r+s) := by
  obtain ⟨f,u,t,e⟩ := a
  obtain ⟨g,v,w,y⟩ := b
  obtain ⟨j,z0⟩ := enumerate ((finSize r).sum (finSize s))
  let F : Fin r ⊕ Fin s → Slot → V l := Sum.elim f g
  have ok (i) (x) : R (F i x) := by
    cases i with
    | inl i => exact (h _).mpr (.inl (u i x))
    | inr i => exact (h _).mpr (.inr (v i x))
  have inj (i k) (x o) (q : F i x = F k o) : i=k ∧ x=o := by
    cases i <;> cases k
    · have r0 := t _ _ _ _ q; exact ⟨congrArg Sum.inl r0.1,r0.2⟩
    · exact False.elim ((d _ _ (u _ _) (v _ _)).1 q)
    · exact False.elim ((d _ _ (u _ _) (v _ _)).1 q.symm)
    have r0 := w _ _ _ _ q; exact ⟨congrArg Sum.inr r0.1,r0.2⟩
  have edge (i k) (x o) : Anti (F i x) (F k o) ↔ i=k ∧ Near x o := by
    constructor
    · intro q; cases i <;> cases k
      · have r0 := (e _ _ _ _).mp q; exact ⟨congrArg Sum.inl r0.1,r0.2⟩
      · exact False.elim ((d _ _ (u _ _) (v _ _)).2 q)
      · exact False.elim ((d _ _ (u _ _) (v _ _)).2 q.symm)
      have r0 := (y _ _ _ _).mp q; exact ⟨congrArg Sum.inr r0.1,r0.2⟩
    rintro ⟨rfl,p⟩
    cases i with
    | inl _ => exact (e _ _ _ _).mpr ⟨rfl,p⟩
    | inr _ => exact (y _ _ _ _).mpr ⟨rfl,p⟩
  refine ⟨fun i => F (j i),fun _ => ok _,?_,?_⟩
  · intro i k x o q
    have t0 := inj _ _ _ _ q
    exact ⟨z0 i k t0.1,t0.2⟩
  intro i k x o
  exact (edge (j i) (j k) x o).trans
    ⟨fun q => ⟨z0 i k q.1,q.2⟩,fun q => ⟨congrArg j q.1,q.2⟩⟩

theorem gridSize (r s : Nat) : Size (Fin r × Fin s) (s*r) := by
  induction r with
  | zero =>
    rw [Nat.mul_zero]
    exact ⟨fun _ => 0,fun x => False.elim (Nat.not_lt_zero _ x.1.isLt),fun x => False.elim (Nat.not_lt_zero _ x.1.isLt),
      fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ r ih =>
    let F : Fin (r+1) × Fin s → (Fin r × Fin s) ⊕ Fin s
      | (⟨0,_⟩,j) => .inr j
      | (⟨i+1,h⟩,j) => .inl (⟨i,Nat.lt_of_succ_lt_succ h⟩,j)
    rw [Nat.mul_succ]
    apply (ih.sum (finSize s)).via F
    · rintro ⟨⟨i,a⟩,j⟩ ⟨⟨k,b⟩,t⟩ e
      cases i <;> cases k <;> unfold F at e <;> first | injection e with q | cases e
      · subst j; rfl
      have x := congrArg (fun p : Fin r × Fin s => p.1.val) q
      have y := congrArg Prod.snd q
      cases x; cases y; rfl
    rintro (⟨i,j⟩|j)
    · exact ⟨(i.succ,j),rfl⟩
    exact ⟨(fz,j),rfl⟩

theorem chooseFour (g : Slot → Nat) (h : ∀ i j, g i = g j → i ≠ j → Near i j) :
    ∃ u : Fin 4 → Slot, ∀ i j, g (u i) = g (u j) → i=j := by
  obtain ⟨f,a⟩ := enumerate (rowSize (opposite (suppress g)))
  let w := fun i : Fin 4 => (⟨i.val,Nat.lt_of_lt_of_le i.isLt (four g h)⟩ :
    Fin (Adaptive.weight (opposite (suppress g))))
  refine ⟨fun i => (f (w i)).val,?_⟩
  intro i j e
  have q := distinct (f (w i)).property (f (w j)).property e
  have u := Decidable.byContradiction (fun d => q (h _ _ e d))
  have eq := congrArg Fin.val (a (w i) (w j) (Subtype.ext u))
  exact Fin.ext eq

theorem copiesLower (p : Plain P) (u : Copies P r) (c : Covered P n) : 4*r ≤ n := by
  obtain ⟨v,t,a,b⟩ := u
  obtain ⟨X,⟨l0,w⟩,C,d,e⟩ := c
  obtain ⟨f,q⟩ := selectFin
    (fun i : Fin r => fun g : Slot → X => ∀ j, C (g j) (v i j))
    (fun i => selectFin (fun j x => C x (v i j)) (fun j => e _ (t i j) (p _ (t i j))))
  let g := fun i j => l0 (f i j)
  have shared (i j : Fin r) (x y : Slot) (z0 : g i x = g j y) :
      i=j ∧ (x=y ∨ Near x y) := by
    by_cases s : v i x = v j y
    · exact ⟨(a i j x y s).1,.inl (a i j x y s).2⟩
    have same := w.inj (f i x) (f j y) z0
    have h := (b i j x y).mp (Real.necessary _ (d (f i x)) _ _ (q i x)
      (by rw [same]; exact q j y) (p _ (t i x)) (p _ (t j y)) s)
    exact ⟨h.1,.inr h.2⟩
  obtain ⟨u,y⟩ := selectFin
    (fun i : Fin r => fun h : Fin 4 → Slot => ∀ x o, g i (h x) = g i (h o) → x=o)
    (fun i => chooseFour (g i) (fun x o z0 s => (shared i i x o z0).2.resolve_left s))
  apply Adaptive.compare (gridSize r 4) (show Size X n from ⟨l0,w⟩) (fun z0 => f z0.1 (u z0.1 z0.2))
  rintro ⟨i,x⟩ ⟨j,o⟩ h
  have q0 : g i (u i x) = g j (u j o) := congrArg l0 h
  have same := (shared _ _ _ _ q0).1
  subst j
  exact congrArg (Prod.mk i) (y i x o q0)

end SedenionPG32.CD.Ratio
