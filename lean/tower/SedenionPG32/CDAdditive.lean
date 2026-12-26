import SedenionPG32.CDSixtyFour

/- Exact additivity when the halves have no common nonzero projections.
   A competing cover can overlap and can use axes outside the demand. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive

variable {k a b c d t : Nat} {l : Level}

def stack (P Q : V l → Prop) : V (.next l) → Prop
  | lo i => P i ∧ i ≠ z
  | hi i => Q i ∧ i ≠ z

instance stackDec (P Q : V l → Prop) [DecidablePred P] [DecidablePred Q] :
    DecidablePred (stack P Q) := by
  intro i
  cases i with
  | lo i => exact instDecidableAnd (p:=P i) (q:=i ≠ z)
  | hi i => exact instDecidableAnd (p:=Q i) (q:=i ≠ z)

def Disjoint (P Q : V l → Prop) := ∀ i, i ≠ z → P i → Q i → False

theorem stackCover {P Q : V (stage k) → Prop} [DecidablePred P] [DecidablePred Q]
    (p : Covered P a) (q : Covered Q b) : Covered (stack P Q) (a+b) := by
  have c : Covered (left (stack P Q)) a := by
    obtain ⟨X,s,F,u,r⟩ := p
    exact ⟨X,s,F,u,fun i w t => r i w.1 t⟩
  have d : Covered (right (stack P Q)) b := by
    obtain ⟨X,s,F,u,r⟩ := q
    exact ⟨X,s,F,u,fun i w t => r i w.1 t⟩
  by_cases pos : 0 < a+b
  · exact joinCover c d pos
  have no : ¬Active (stack P Q) := by
    rintro ⟨i,u,_⟩
    cases i with
    | lo i =>
      exact pos (Nat.lt_of_lt_of_le (bitPos (show Active P from ⟨i,u⟩))
        (Nat.le_trans (weak (packOne _) p) (Nat.le_add_right _ _)))
    | hi i =>
      exact pos (Nat.lt_of_lt_of_le (bitPos (show Active Q from ⟨i,u⟩))
        (Nat.le_trans (weak (packOne _) q) (Nat.le_add_left _ _)))
  rw [Nat.eq_zero_of_not_pos pos]
  exact ⟨Fin 0,finSize _,fun _ _ => False,fun i => False.elim (Nat.not_lt_zero _ i.isLt),
    fun i u v => False.elim (no ⟨i,u,v⟩)⟩

/-- Use binary words to count occupied labels without forming a quotient. -/
def Used (t : Nat) (P : V l → Prop) (f : V l → Nat) (j : V (level t)) :=
  ∃ i, P i ∧ i ≠ z ∧ f i = index j

instance usedDec (t : Nat) (P : V l → Prop) [DecidablePred P] (f : V l → Nat) :
    DecidablePred (Used t P f) := by intro i; unfold Used; infer_instance

theorem usedCost {P : V l → Prop} [DecidablePred P] {f : V l → Nat}
    (h : Legal (required P) t f) : Covered P (setSize (Used t P f)) := by
  let C := fun j : {i // Used t P f i} => fun x => P x ∧ f x = index j.val
  refine ⟨_,hasSize _,C,?_,?_⟩
  · intro j
    have u : DecidablePred (C j) := by intro i; unfold C; infer_instance
    exact Real.sufficient _ (fun i y v w p q =>
      (h i ⟨v.1,p⟩).2 y ⟨w.1,q⟩ (v.2.trans w.2.symm))
  intro i a b
  have e : f i < 2^depth (level t) := by
    rw [depth_level]; exact Nat.lt_trans (h i ⟨a,b⟩).1 Nat.lt_two_pow_self
  obtain ⟨j,r⟩ := (index_numbers _).onto (f i) e
  exact ⟨⟨j,i,a,b,r.symm⟩,a,r.symm⟩

theorem usedBound {P Q : V l → Prop} [DecidablePred P] [DecidablePred Q]
    {f g : V l → Nat} (h : Legal (required P) t f) (j : Legal (required Q) t g)
    (e : ∀ i u, required P i → required Q u → f i ≠ g u) :
    setSize (Used t P f) + setSize (Used t Q g) ≤ t := by
  let X := {i // Used t P f i}
  let Y := {i // Used t Q g i}
  let F (x : X) : Fin t := ⟨index x.val,by
    obtain ⟨i,a,b,w⟩ := x.property; rw [← w]; exact (h i ⟨a,b⟩).1⟩
  let G (y : Y) : Fin t := ⟨index y.val,by
    obtain ⟨i,a,b,w⟩ := y.property; rw [← w]; exact (j i ⟨a,b⟩).1⟩
  have sep (x : X) (y : Y) : F x ≠ G y := by
    obtain ⟨i,a,b,p⟩ := x.property
    obtain ⟨u,c,d,q⟩ := y.property
    exact fun r => e i u ⟨a,b⟩ ⟨c,d⟩ (p.trans ((congrArg Fin.val r).trans q.symm))
  apply Adaptive.compare ((hasSize _).sum (hasSize _)) (finSize t) (Sum.elim F G)
  rintro (x|x) (y|y) u
  · exact congrArg Sum.inl (Subtype.ext ((index_numbers _).inj _ _ (congrArg Fin.val u)))
  · exact False.elim (sep _ _ u)
  · exact False.elim (sep _ _ u.symm)
  exact congrArg Sum.inr (Subtype.ext ((index_numbers _).inj _ _ (congrArg Fin.val u)))

theorem stackMin {P Q : V (stage k) → Prop} [DecidablePred P] [DecidablePred Q]
    (d : Disjoint P Q) (p : Minimum P a) (q : Minimum Q b) :
    Minimum (stack P Q) (a+b) := by
  refine ⟨stackCover p.1 q.1,?_⟩
  intro t c
  obtain ⟨f,h⟩ := labelCover c
  have x : Legal (required P) t (fun i => f (lo i)) := by
    intro i u
    have s := h (lo i) ⟨u,lo_ne u.2⟩
    exact ⟨s.1,fun j v e n => anti_lift.mp
      (s.2 (lo j) ⟨v,lo_ne v.2⟩ e (fun w => n (lo.inj w)))⟩
  have y : Legal (required Q) t (fun i => f (hi i)) := by
    intro i u
    have s := h (hi i) ⟨u,hi_ne _⟩
    exact ⟨s.1,fun j v e n => (Sparse.upperAnti u.2 v.2).mp
      (s.2 (hi j) ⟨v,hi_ne _⟩ e (fun w => n (hi.inj w)))⟩
  refine Nat.le_trans (Nat.add_le_add (p.2 _ (usedCost x)) (q.2 _ (usedCost y)))
    (usedBound x y ?_)
  intro i j u v w
  have e := (mixed_rigidity u.2 v.2).mp ((h (lo i) ⟨u,lo_ne u.2⟩).2 (hi j)
    ⟨v,hi_ne _⟩ w (by intro z0; cases z0))
  subst j; exact d i u.2 u.1 v.1

theorem markPack {S : V l → Prop} (p : Packed S a) :
    Packed (fun i => S i ∧ i ≠ z) a := by
  obtain ⟨f,u,w⟩ := p
  exact ⟨f,fun i => ⟨u i,(u i).2⟩,w⟩

theorem stackMax {P Q : V (stage k) → Prop} [DecidablePred P] [DecidablePred Q]
    (d : Disjoint P Q) (p : Maximum P a) (q : Maximum Q b) :
    Maximum (stack P Q) (a+b) := by
  refine ⟨joinPack (fun i w x y => d i w x.1 y.1) (markPack p.1) (markPack q.1),?_⟩
  intro n c
  obtain ⟨T,g,v⟩ := asSet c
  have s : setSize T = n :=
    Nat.le_antisymm (Adaptive.compare (hasSize T) v.1 id (fun _ _ w => w))
      (Adaptive.compare v.1 (hasSize T) id (fun _ _ w => w))
  have x : Packed P (setSize (left T)) := onSet (hasSize _) (fun i j u w ne h =>
    v.2.1 _ _ u w (fun e => ne (lo.inj e)) (anti_lift.mpr h))
    (fun i u => (v.2.2 (lo i) u).1)
  have y : Packed Q (setSize (right T)) := by
    have r i (u : right T i) : Q i ∧ i ≠ z := (v.2.2 (hi i) u).1
    exact onSet (hasSize _) (fun i j u w ne h =>
      v.2.1 _ _ u w (fun e => ne (hi.inj e))
        ((Sparse.upperAnti (r i u).2 (r j w).2).mpr h)) r
  rw [← s]
  exact Nat.add_le_add (p.2 _ x) (q.2 _ y)

end SedenionPG32.CD.Ratio
