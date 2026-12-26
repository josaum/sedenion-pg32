import SedenionPG32.CDSearch

namespace SedenionPG32.CD.Adaptive
open V Passes
variable {n : Level} {k m : Nat}

def required (S : V n → Prop) (i : V n) := S i ∧ i ≠ z

def pieceSet (S : V n → Prop) (f : V n → Nat) (a : Fin m) (i : V n) :=
  required S i ∧ f i = a.val

theorem pieceFree {S : V n → Prop} [DecidablePred S] {f : V n → Nat}
    (p : Legal (required S) m f) (a : Fin m) : Real.TwoSided (pieceSet S f a) := by
  have d : DecidablePred (pieceSet S f a) := by
    intro i; unfold pieceSet required; infer_instance
  apply Real.sufficient
  intro i j u v _ _ e
  exact (p i u.1).2 j v.1 (u.2.trans v.2.symm) e

theorem legalCover {S : V n → Prop} [DecidablePred S] {f : V n → Nat}
    (p : Legal (required S) m f) : Covered S m :=
  ⟨Fin m,finSize m,pieceSet S f,pieceFree p,
    fun i a b => ⟨⟨f i,(p i ⟨a,b⟩).1⟩,⟨a,b⟩,rfl⟩⟩

/-- Assign each demanded axis to just one of the covering supports.
    Neither the competing supports nor their possible overlaps need a
    decidable membership test. -/
theorem labelCover {S : V n → Prop} [DecidablePred S] (p : Covered S m) :
    ∃ f, Legal (required S) m f := by
  obtain ⟨X,⟨u,z0⟩,C,h,t⟩ := p
  let R := fun i a => required S i → ∃ x, C x i ∧ u x = a
  have each : ∀ i, ∃ a, R i a := by
    intro i
    by_cases b : S i ∧ i ≠ z
    · obtain ⟨x,v⟩ := t i b.1 b.2
      exact ⟨u x,fun _ => ⟨x,v,rfl⟩⟩
    exact ⟨0,fun v => False.elim (b v)⟩
  obtain ⟨f,e⟩ := select_finite R each
  refine ⟨f,?_⟩
  intro i a
  obtain ⟨x,s,g⟩ := e i a
  refine ⟨g ▸ z0.lt x,?_⟩
  intro j b eq ne
  obtain ⟨y,w,v⟩ := e j b
  have same := z0.inj x y (g.trans (eq.trans v.symm))
  exact Real.necessary _ (h x) _ _ s (by rw [same]; exact w) a.2 b.2 ne

def trial (S : V n → Prop) [DecidablePred S] (m : Nat) :=
  search m (tasks S) [] (fun _ => 0) 0

theorem feasible {S : V n → Prop} [DecidablePred S] {f : V n → Nat}
    (h : trial S m = some f) : Legal (required S) m f := by
  have e : Legal (scope ([] : List (V n))) m (fun _ => 0) := fun _ p => False.elim p
  have a := sound (tasks S) [] _ _ 0 e h
  exact restrict a (fun i p => .inl ((requested S i).mpr p)) (fun _ _ => rfl)

theorem exhaustive {S : V n → Prop} [DecidablePred S] (p : Covered S m) :
    ∃ f, trial S m = some f := by
  obtain ⟨f,u⟩ := labelCover p
  refine complete _ _ _ f 0 ?_ (fun _ h => False.elim h)
  exact restrict u (fun i q => q.elim (requested S i).mp (fun h => False.elim h)) (fun _ _ => rfl)

variable {X : Type}

def test (T : Nat → Option X) (a : Nat) :=
  match T a with
  | some x => some (a,x)
  | none => none

def first (T : Nat → Option X) : Nat → Option (Nat × X)
  | 0 => test T 0
  | l+1 => match first T l with
    | some y => some y
    | none => test T (l+1)

theorem miss {T : Nat → Option X} {l : Nat} (e : first T l = none)
    (a : Nat) (h : a ≤ l) : T a = none := by
  have fail : ∀ i, test T i = none → T i = none := by
    intro i v; unfold test at v; cases w : T i with
    | none => rfl
    | some y => rw [w] at v; cases v
  induction l with
  | zero =>
    have v := Nat.eq_zero_of_le_zero h; subst a; exact fail 0 e
  | succ l ih =>
    rw [first] at e
    cases v : first T l with
    | some y => rw [v] at e; cases e
    | none =>
      rw [v] at e
      by_cases t : a = l+1
      · subst a; exact fail _ e
      exact ih v (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h t))

theorem selected {T : Nat → Option X} {l : Nat} {p : Nat × X} (e : first T l = some p) :
    T p.1 = some p.2 ∧ ∀ a, a < p.1 → T a = none := by
  have get : ∀ i, test T i = some p → p.1 = i ∧ T p.1 = some p.2 := by
    intro i v; unfold test at v; cases w : T i with
    | none => rw [w] at v; cases v
    | some y =>
      rw [w] at v; have d : (i,y) = p := Option.some.inj v; subst p; exact ⟨rfl,w⟩
  induction l with
  | zero =>
    obtain ⟨u,v⟩ := get 0 e
    exact ⟨v,fun a h => False.elim (Nat.not_lt_zero a (u ▸ h))⟩
  | succ l ih =>
    rw [first] at e
    cases v : first T l with
    | some y =>
      rw [v] at e; have t : y = p := Option.some.inj e; subst y; exact ih v
    | none =>
      rw [v] at e
      obtain ⟨u,w⟩ := get _ e
      refine ⟨w,?_⟩
      intro a h; rw [u] at h
      exact miss v _ (Nat.le_of_lt_succ h)

/-- Returns the minimum number of classes and a colour for each demanded
    axis. Values on the complement are immaterial. The fallback branch is
    excluded by the universal band cover. -/
def plan (k : Nat) (S : V (stage k) → Prop) [DecidablePred S] :=
  match first (trial S) (2^k) with
  | some p => p
  | none => (0,fun _ => 0)

theorem planSpec (k : Nat) (S : V (stage k) → Prop) [DecidablePred S] :
    Legal (required S) (plan k S).1 (plan k S).2 ∧ Minimum S (plan k S).1 := by
  obtain ⟨f,a⟩ := exhaustive (bands k S)
  unfold plan
  cases e : first (trial S) (2^k) with
  | none =>
    have h := (miss e _ (Nat.le_refl _)).symm.trans a
    cases h
  | some p =>
    obtain ⟨v,w⟩ := selected e
    have ok := feasible v
    refine ⟨ok,legalCover ok,?_⟩
    intro m c
    cases Nat.lt_or_ge m p.1 with
    | inr t => exact t
    | inl t =>
      obtain ⟨g,h⟩ := exhaustive c
      have z0 := (w m t).symm.trans h
      cases z0

end SedenionPG32.CD.Adaptive
