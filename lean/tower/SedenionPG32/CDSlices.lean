import SedenionPG32.CDTree

/- A binary painting blocks all horizontal matches. Within one shade
   the tree cover is exact, with a constructive packing of the same size. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive

variable {k m n : Nat} {l : Level}

def Clear : (k : Nat) → (V (stage k) → Prop) → Prop
  | 0, _ => True
  | k+1, S => Clear k (left S) ∧ Clear k (right S) ∧
    ∀ i, i ≠ z → S (lo i) → S (hi i) → False

theorem packOne (S : V l → Prop) [DecidablePred S] :
    Packed S (GL.bit (Active S)) := by
  by_cases a : Active S
  · unfold GL.bit; rw [ite_eq_left a]
    obtain ⟨i,p⟩ := a
    exact ⟨fun _ => i,fun _ => p,fun x y ne =>
      False.elim (ne ((by decide : ∀ i j : Fin 1, i = j) x y))⟩
  unfold GL.bit; rw [ite_eq_right a]
  exact ⟨fun _ => z,fun i => False.elim (Nat.not_lt_zero _ i.isLt),
    fun i => False.elim (Nat.not_lt_zero _ i.isLt)⟩

theorem joinPack {S : V (.next (stage k)) → Prop}
    (d : ∀ i, i ≠ z → S (lo i) → S (hi i) → False)
    (p : Packed (left S) m) (q : Packed (right S) n) : Packed S (m+n) := by
  obtain ⟨f,a,b⟩ := p
  obtain ⟨g,c,e⟩ := q
  obtain ⟨u,t⟩ := enumerate ((finSize m).sum (finSize n))
  let F : Fin m ⊕ Fin n → V (.next (stage k)) :=
    Sum.elim (fun i => lo (f i)) (fun i => hi (g i))
  have ok (i) : S (F i) ∧ F i ≠ z := by
    cases i with
    | inl i => exact ⟨(a i).1,lo_ne (a i).2⟩
    | inr i => exact ⟨(c i).1,hi_ne _⟩
  have cross (i j) : ¬Anti (lo (f i)) (hi (g j)) := by
    intro h
    have r := (mixed_rigidity (a i).2 (c j).2).mp h
    exact d (g j) (c j).2 (r ▸ (a i).1) (c j).1
  have dis (i j) (ne : i ≠ j) : F i ≠ F j ∧ ¬Anti (F i) (F j) := by
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have h := b i j (fun r => ne (congrArg Sum.inl r))
        exact ⟨fun w => h.1 (lo.inj w),fun w => h.2 (anti_lift.mp w)⟩
      | inr j => exact ⟨(by intro r; cases r),cross i j⟩
    | inr i =>
      cases j with
      | inl j => exact ⟨(by intro r; cases r),fun w => cross j i w.symm⟩
      | inr j =>
        have h := e i j (fun r => ne (congrArg Sum.inr r))
        exact ⟨fun w => h.1 (hi.inj w),fun w =>
          h.2 ((Sparse.upperAnti (c i).2 (c j).2).mp w)⟩
  exact ⟨fun i => F (u i),fun i => ok _,fun i j ne => dis _ _ (fun r => ne (t i j r))⟩

theorem treePack {S : V (stage k) → Prop} [DecidablePred S] (h : Clear k S) :
    Packed S (width k S) := by
  induction k with
  | zero => exact packOne S
  | succ k ih =>
    rw [width]
    by_cases a : Active (left S) ∨ Active (right S)
    · rw [ite_eq_left a]
      exact joinPack h.2.2 (ih h.1) (ih h.2.1)
    rw [ite_eq_right a]
    exact packOne S

theorem packedSub {S T : V l → Prop} (d : ∀ i, T i → S i) (p : Packed T m) : Packed S m := by
  obtain ⟨f,a,b⟩ := p
  exact ⟨f,fun i => ⟨d _ (a i).1,(a i).2⟩,b⟩

def paint (f : A → Bool) : (k : Nat) → V (stage k) → Bool
  | 0, i => f i
  | k+1, lo i => paint f k i
  | k+1, hi i => !(paint f k i)

def shade (k : Nat) (S : V (stage k) → Prop) (f : A → Bool) (b : Bool)
    (x : V (stage k)) := S x ∧ paint f k x = b

instance shadeDec (k : Nat) (S : V (stage k) → Prop) [DecidablePred S] (f : A → Bool)
    (b : Bool) : DecidablePred (shade k S f b) := by
  intro i; unfold shade; infer_instance

theorem clearMono {S T : V (stage k) → Prop} (h : Clear k S) (e : ∀ i, T i → S i) :
    Clear k T := by
  induction k with
  | zero => exact trivial
  | succ k ih =>
    exact ⟨ih h.1 (fun i => e (lo i)),ih h.2.1 (fun i => e (hi i)),
      fun i d a b => h.2.2 i d (e _ a) (e _ b)⟩

theorem noMatch (k : Nat) (S : V (stage k) → Prop) (f : A → Bool) (b : Bool) :
    Clear k (shade k S f b) := by
  induction k generalizing b with
  | zero => exact trivial
  | succ k ih =>
    refine ⟨ih (left S) b,clearMono (ih (right S) (!b)) ?_,?_⟩
    · intro i h
      have e : (!(paint f k i)) = b := h.2
      exact ⟨h.1,by rw [← e,Bool.not_not]⟩
    intro i _ a c
    have d : paint f k i = !(paint f k i) := a.2.trans c.2.symm
    revert d; cases paint f k i <;> decide

def score (k : Nat) (S : V (stage k) → Prop) [DecidablePred S] (f : A → Bool) (b : Bool) :=
  width k (shade k S f b)

theorem scoreBound {S : V (stage k) → Prop} [DecidablePred S] (p : Maximum S m)
    (f : A → Bool) (b : Bool) : score k S f b ≤ m :=
  p.2 _ (packedSub (fun _ t => t.1) (treePack (noMatch k S f b)))

end SedenionPG32.CD.Ratio
