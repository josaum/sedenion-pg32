import SedenionPG32.CDObstruction
namespace SedenionPG32.CD
open V
variable {n : Level}

/-- Constructive finite quantification, used for the octonion base and finite checks. -/
instance allV : {l : Level} → (P : V l → Prop) → [DecidablePred P] → Decidable (∀ x, P x)
  | .base, P, d =>
    match d pt with
    | isTrue h => isTrue (by intro x; cases x; exact h)
    | isFalse h => isFalse (fun f => h (f pt))
  | .next l, P, d =>
    match @allV l (fun i => P (lo i)) (fun i => d (lo i)) with
    | isFalse h => isFalse (fun f => h (fun i => f (lo i)))
    | isTrue h =>
      match @allV l (fun i => P (hi i)) (fun i => d (hi i)) with
      | isFalse t => isFalse (fun f => t (fun i => f (hi i)))
      | isTrue t => isTrue (by intro x; cases x with
                              | lo i => exact h i
                              | hi i => exact t i)

/-- A constructive counterexample principle for finite binary cubes. -/
theorem scan (P : V n → Prop) [d : DecidablePred P] :
    (∀ i, P i) ∨ ∃ i, ¬ P i := by
  induction n with
  | base =>
    cases d pt with
    | isTrue h => exact .inl (by intro i; cases i; exact h)
    | isFalse h => exact .inr ⟨pt, h⟩
  | next l ih =>
    cases @ih (fun i => P (lo i)) (fun i => d (lo i)) with
    | inr e => obtain ⟨i,h⟩ := e; exact .inr ⟨lo i, h⟩
    | inl a =>
      cases @ih (fun i => P (hi i)) (fun i => d (hi i)) with
      | inr e => obtain ⟨i,h⟩ := e; exact .inr ⟨hi i, h⟩
      | inl b =>
        exact .inl (by intro i; cases i with
                          | lo j => exact a j
                          | hi j => exact b j)

/-- Closure of the coordinate indices under addition in F₂ⁿ. Include index 0. -/
def Closed (S : V n → Prop) : Prop := ∀ i j, S i → S j → S (i ⊹ j)
def Compatible (S : V n → Prop) : Prop :=
  ∀ i j, S i → S j → i ≠ z → j ≠ z → i ≠ j → Anti i j

theorem compatible_mono {S T : V n → Prop} (h : ∀ i, S i → T i) (t : Compatible T) :
    Compatible S := fun i j a b => t i j (h i a) (h j b)

abbrev stage (k : Nat) := Level.next (.next (.next (level k)))

theorem octonions : Compatible (fun _ : V (stage 0) => True) := by
  unfold Compatible Anti
  decide +kernel

def vertical (u : V n) (i : V (.next n)) : Prop :=
  i = z ∨ i = lo u ∨ i = hi z ∨ i = hi u

theorem vertical_compatible {u : V n} (hu : u ≠ z) : Compatible (vertical u) := by
  intro i j a b h g d
  rcases a with e|e|e|e <;> subst i
  · exact False.elim (h rfl)
  all_goals rcases b with e|e|e|e <;> subst j
  all_goals first
    | exact False.elim (g rfl)
    | exact False.elim (d rfl)
    | exact vertical_base hu
    | exact vertical_side hu
    | exact vertical_top hu
    | exact (vertical_base hu).symm
    | exact (vertical_side hu).symm
    | exact (vertical_top hu).symm

def old (S : V n → Prop) : V (.next n) → Prop
  | lo i => S i
  | hi _ => False

theorem absolute (S : V n → Prop) : Compatible (old S) ↔ Compatible S := by
  constructor
  · intro h i j a b x y d
    exact anti_lift.mp (h (lo i) (lo j) a b (lo_ne x) (lo_ne y) (fun e => d (lo.inj e)))
  · intro h i j a b x y d
    cases i with
    | hi => exact False.elim a
    | lo i =>
      cases j with
      | hi => exact False.elim b
      | lo j => exact anti_lift.mpr (h i j a b (fun e => x (congrArg lo e))
                  (fun e => y (congrArg lo e)) (fun e => d (congrArg lo e)))

/-- A code for the octonion block, or a vertical line born at any doubling. -/
def Block : Nat → Type
  | 0 => Unit
  | k+1 => Block k ⊕ {u : V (stage k) // u ≠ z}

def carrier : (k : Nat) → Block k → V (stage k) → Prop
  | 0, _ => fun _ => True
  | k+1, .inl b => old (carrier k b)
  | _+1, .inr u => vertical u.val

theorem blocks_compatible (k : Nat) (b : Block k) : Compatible (carrier k b) := by
  induction k with
  | zero => exact octonions
  | succ k ih =>
    change Block k ⊕ {u : V (stage k) // u ≠ z} at b
    cases b with
    | inl b => exact (absolute _).mpr (ih b)
    | inr u => exact vertical_compatible u.property

theorem forced_vertical {k : Nat} {S : V (.next (stage k)) → Prop} (cl : Closed S)
    (ok : Compatible S) {u : V (stage k)} (h : S (hi u)) (hu : u ≠ z) :
    ∀ i, S i → vertical u i := by
  have base : ∀ a, S (lo a) → a ≠ z → a = u := by
    intro a ha da
    exact (mixed_rigidity da hu).mp
      (ok _ _ ha h (lo_ne da) (hi_ne _) (by intro e; cases e))
  intro i p
  cases i with
  | lo a =>
    by_cases e : a = z
    · exact .inl (congrArg lo e)
    · exact .inr (.inl (congrArg lo (base a p e)))
  | hi a =>
    by_cases e : u = a
    · exact .inr (.inr (.inr (congrArg hi e.symm)))
    · have f := base (u ⊹ a) (cl _ _ h p) (sum_ne e)
      have g := cancel u a
      rw [f, self_add] at g
      exact .inr (.inr (.inl (congrArg hi g.symm)))

/-- Projective classification at every level n = 3+k. The old copy can be
    descended into, or closure and a non-apex point force one vertical line. -/
theorem classification (k : Nat) (S : V (stage k) → Prop) [d : DecidablePred S]
    (cl : Closed S) : Compatible S ↔ ∃ b : Block k, ∀ i, S i → carrier k b i := by
  constructor
  · intro ok
    induction k with
    | zero => exact ⟨(), fun _ _ => True.intro⟩
    | succ k ih =>
      cases @scan (stage k) (fun a => S (hi a) → a = z) (fun a => by
        letI := d (hi a)
        exact inferInstance) with
      | inr counter =>
        obtain ⟨a,p⟩ := counter
        by_cases q : S (hi a)
        · have da : a ≠ z := fun e => p (fun _ => e)
          exact ⟨Sum.inr ⟨a,da⟩, forced_vertical cl ok q da⟩
        · exact False.elim (p (fun ha => False.elim (q ha)))
      | inl apex =>
        by_cases p : S (hi z)
        · let w : V (stage k) := hi z
          refine ⟨Sum.inr ⟨w,hi_ne _⟩, ?_⟩
          intro i a
          change vertical w i
          cases i with
          | hi i => exact .inr (.inr (.inl (congrArg hi (apex i a))))
          | lo i =>
            have h := apex (i ⊹ z) (cl _ _ a p)
            exact .inl (congrArg lo ((add_z i).symm.trans h))
        · let T : V (stage k) → Prop := fun a => S (lo a)
          have ct : Closed T := fun i j a b => cl (lo i) (lo j) a b
          have ot : Compatible T := by
            apply (absolute T).mp
            apply compatible_mono _ ok
            intro i a
            cases i with
            | lo => exact a
            | hi => exact False.elim a
          obtain ⟨b,sub⟩ := @ih T (fun i => d (lo i)) ct ot
          refine ⟨Sum.inl b, ?_⟩
          intro i a
          cases i with
          | lo i => exact sub i a
          | hi i => exact False.elim (p ((apex i a) ▸ a))
  · intro h
    obtain ⟨b,sub⟩ := h
    exact compatible_mono sub (blocks_compatible k b)

/-- If compatibility fails, two active units commute on a specific basis column. -/
theorem bad_column (S : V n → Prop) [DecidablePred S] (h : ¬ Compatible S) :
    ∃ i j k, S i ∧ S j ∧ i ≠ z ∧ j ≠ z ∧ i ≠ j ∧ chain i j k = chain j i k := by
  let T := fun i j k => S i → S j → i ≠ z → j ≠ z → i ≠ j →
                          chain i j k = !(chain j i k)
  have d : ∀ i j k, Decidable (T i j k) := by
    intro i j k; unfold T; infer_instance
  cases @scan n (fun i => ∀ j k, T i j k) (fun i => @allV n _ (fun j => @allV n _ (d i j))) with
  | inl ok => exact False.elim (h (fun i j a b x y e k => ok i j k a b x y e))
  | inr q =>
    obtain ⟨i,a⟩ := q
    cases @scan n (fun j => ∀ k, T i j k) (fun j => @allV n _ (d i j)) with
    | inl ok => exact False.elim (a ok)
    | inr r =>
      obtain ⟨j,b⟩ := r
      cases @scan n (T i j) (d i j) with
      | inl ok => exact False.elim (b ok)
      | inr t =>
        obtain ⟨k,c⟩ := t
        by_cases si : S i
        · by_cases sj : S j
          · by_cases x : i = z
            · exact False.elim (c (fun _ _ p => False.elim (p x)))
            by_cases y : j = z
            · exact False.elim (c (fun _ _ _ p => False.elim (p y)))
            by_cases e : i = j
            · exact False.elim (c (fun _ _ _ _ p => False.elim (p e)))
            refine ⟨i,j,k,si,sj,x,y,e,?_⟩
            have f : chain i j k ≠ !(chain j i k) := fun p => c (fun _ _ _ _ _ => p)
            revert f
            cases chain i j k <;> cases chain j i k <;> decide
          · exact False.elim (c (fun _ p => False.elim (sj p)))
        · exact False.elim (c (fun p => False.elim (si p)))

end SedenionPG32.CD
