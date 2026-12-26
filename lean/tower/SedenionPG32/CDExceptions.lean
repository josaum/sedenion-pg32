import SedenionPG32.SlimResults

/- An effective exceptional family for the hereditary 13/10 question.
   Minimality is for induced subdemands, not arbitrary changes of edges. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive Passes

variable {k n m : Nat} {S : V (stage k) → Prop} [DecidablePred S]

attribute [local instance] SedenionPG32.CD.exFin
variable {l : Level} {P : V l → Prop}

def Exceptional (P : V l → Prop) :=
  ∃ n m, Minimum P n ∧ Maximum P m ∧ 13*m < 10*n

def MinimalBad (P : V l → Prop) :=
  Exceptional P ∧ ∀ (T : V l → Prop) [DecidablePred T], (∀ i, T i → P i) →
    Exceptional T → ∀ i, P i → T i

def Hereditary (P : V l → Prop) :=
  ∀ (T : V l → Prop) [DecidablePred T], (∀ i, T i → P i) → ¬Exceptional T

def safeTest (P : V l → Prop) [DecidablePred P] : Bool := !(decide (WalkSeven P))

theorem singleBad (h : TwoRows k S) (w : Spanning S 1) : Exceptional S := by
  obtain ⟨u,v,t,a⟩ := existsBoth k S
  have d : v ≤ 3 := spanningBound w a.1
  obtain ⟨f,p,b,e,_⟩ := w
  have q : 4 ≤ u := copiesLower (twoRowsPlain h) (r:=1) ⟨f,p,b,e⟩ t.1
  exact ⟨u,v,t,a,Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 13 d)
    (Nat.lt_of_lt_of_le (by decide : 13*3 < 10*4) (Nat.mul_le_mul_left 10 q))⟩

theorem oneImage (w : SevenCycle P) :
    ∃ (T : V l → Prop) (_ : DecidablePred T), (∀ i, T i → P i) ∧ Spanning T 1 := by
  obtain ⟨f,a,b,c⟩ := w
  let T (x : V l) := ∃ i, f i = x
  have g : DecidablePred T := by intro i; unfold T; infer_instance
  have e : ∀ i j : Fin 1, i=j := by decide +kernel
  refine ⟨T,g,?_,fun _ => f,fun _ i => ⟨i,rfl⟩,fun i j x y q => ⟨e i j,b x y q⟩,
    fun i j x y => ⟨fun q => ⟨e i j,(c x y).mp q⟩,fun q => (c x y).mpr q.2⟩,?_⟩
  · rintro _ ⟨i,rfl⟩; exact a i
  intro x t
  exact ⟨fz,t⟩

theorem atLeastSeven [DecidablePred P] (w : SevenCycle P) : 7 ≤ setSize P := by
  obtain ⟨f,u,t,_⟩ := w
  exact Adaptive.compare (finSize 7) (hasSize P) (fun i => ⟨f i,u i⟩)
    (fun i j e => t i j (congrArg Subtype.val e))

theorem atMostSeven [DecidablePred P] (w : Spanning P 1) : setSize P ≤ 7 := by
  obtain ⟨f,_,_,_,v⟩ := w
  have hit (x) : ∃ i, P x → f fz i = x := by
    by_cases u : P x
    · obtain ⟨t,i,j⟩ := v x u
      have d : t = fz := (by decide +kernel : ∀ i : Fin 1, i=fz) t
      subst t; exact ⟨i,fun _ => j⟩
    exact ⟨fz,fun g => False.elim (u g)⟩
  obtain ⟨g,a⟩ := select_finite (fun x i => P x → f fz i = x) hit
  apply Adaptive.compare (hasSize P) (finSize 7) (fun x => g x.val)
  intro i j e
  exact Subtype.ext ((a _ i.property).symm.trans
    ((congrArg (f fz) e).trans (a _ j.property)))

theorem badIff (h : TwoRows k S) : MinimalBad S ↔ Spanning S 1 := by
  constructor
  · rintro ⟨⟨_,_,t,a,q⟩,d⟩
    obtain ⟨T,g,e,w⟩ := oneImage (detection h t a q)
    have j := d T e (singleBad (twoRowsSub h e) w)
    obtain ⟨f,v,b,c,r⟩ := w
    exact ⟨f,fun _ _ => e _ (v _ _),b,c,fun i p => r i (j i p)⟩
  intro w
  refine ⟨singleBad h w,?_⟩
  rintro T g e ⟨_,_,t,a,q⟩ i u
  apply Decidable.byContradiction
  intro r
  have v := atLeastSeven (detection (twoRowsSub h e) t a q)
  exact Nat.not_le_of_gt (countStrict e u r) (Nat.le_trans (atMostSeven w) v)

theorem hereditaryIff (h : TwoRows k S) : Hereditary S ↔ ¬SevenCycle S := by
  constructor
  · intro a w
    obtain ⟨T,g,e,v⟩ := oneImage w
    exact a T e (singleBad (twoRowsSub h e) v)
  rintro u T _ e ⟨_,_,t,a,q⟩
  exact u (liftSeven e (detection (twoRowsSub h e) t a q))

theorem safeSpec (h : TwoRows k S) : safeTest S = true ↔ Hereditary S := by
  apply Iff.trans _ (hereditaryIff h).symm
  constructor
  · rintro d ⟨f,u,_,a⟩
    have w : WalkSeven S :=
      ⟨f (slot 0),f (slot 1),f (slot 2),f (slot 3),f (slot 4),f (slot 5),f (slot 6),
        u _,u _,u _,u _,u _,u _,u _,(a _ _).mpr (by decide),(a _ _).mpr (by decide),
        (a _ _).mpr (by decide),(a _ _).mpr (by decide),(a _ _).mpr (by decide),
        (a _ _).mpr (by decide),(a _ _).mpr (by decide)⟩
    unfold safeTest at d
    rw [decide_eq_true w] at d; cases d
  intro d
  have w : ¬WalkSeven S := fun t => d (walkInduced (twoRowsFive h) t)
  unfold safeTest
  rw [decide_eq_false w]; rfl

end SedenionPG32.CD.Ratio
