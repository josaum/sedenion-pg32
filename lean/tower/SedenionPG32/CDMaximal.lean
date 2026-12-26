import SedenionPG32.CDClassification

namespace SedenionPG32.CD
open V
variable {n : Level}

def line (a b i : V n) : Prop := i = z ∨ i = a ∨ i = b ∨ i = a ⊹ b

theorem line_closed (a b : V n) : Closed (line a b) := by
  intro i j h g
  rcases h with e|e|e|e <;> subst i
  · rw [z_add]; exact g
  all_goals rcases g with e|e|e|e <;> subst j
  all_goals first
    | exact .inl (self_add _)
    | exact .inr (.inl (add_z _))
    | exact .inr (.inr (.inl (add_z _)))
    | exact .inr (.inr (.inr (add_z _)))
    | exact .inr (.inr (.inr rfl))
    | exact .inr (.inr (.inr (comm _ _)))
    | exact .inr (.inr (.inl (cancel a b)))
    | exact .inr (.inl (by rw [comm a b, cancel]))
    | exact .inr (.inr (.inl (by rw [comm _ a, cancel])))
    | exact .inr (.inl (by rw [comm _ b, comm a b, cancel]))

theorem closed_vertical (u : V n) : Closed (vertical u) := by
  have h : lo u ⊹ hi z = hi u := congrArg hi (add_z u)
  have e := line_closed (lo u) (hi z)
  unfold line at e
  rw [h] at e
  exact e

theorem closed_block (k : Nat) (b : Block k) : Closed (carrier k b) := by
  induction k with
  | zero => exact fun _ _ _ _ => True.intro
  | succ k ih =>
    change Block k ⊕ {u : V (stage k) // u ≠ z} at b
    cases b with
    | inr u => exact closed_vertical u.val
    | inl b =>
      intro i j p q
      change V (.next (stage k)) at i j
      cases i with
      | hi => exact False.elim p
      | lo i =>
        cases j with
        | hi => exact False.elim q
        | lo j => exact ih b i j p q

theorem wide (k : Nat) (b : Block k) :
    ∃ i j, carrier k b i ∧ carrier k b j ∧ i ≠ z ∧ j ≠ z ∧ i ≠ j := by
  induction k with
  | zero => exact ⟨lo (hi z),hi z,True.intro,True.intro,lo_ne (hi_ne _),hi_ne _,by intro e; cases e⟩
  | succ k ih =>
    change Block k ⊕ {u : V (stage k) // u ≠ z} at b
    cases b with
    | inl b =>
      obtain ⟨i,j,p,q,a,c,d⟩ := ih b
      exact ⟨lo i,lo j,p,q,lo_ne a,lo_ne c,fun e => d (lo.inj e)⟩
    | inr u =>
      exact ⟨lo u.val,hi z,.inr (.inl rfl),.inr (.inr (.inl rfl)),lo_ne u.property,
        hi_ne _,by intro e; cases e⟩

theorem only_old {u a : V n} (x : a ≠ z) (p : vertical u (lo a)) : a = u := by
  rcases p with h|h|h|h
  · exact False.elim (lo_ne x h)
  · exact lo.inj h
  · cases h
  · cases h

/-- Codes are nonredundant. A block cannot be included in a different one. -/
theorem antichain (k : Nat) (a b : Block k)
    (inc : ∀ i, carrier k a i → carrier k b i) : a = b := by
  induction k with
  | zero => exact @Subsingleton.elim Unit _ a b
  | succ k ih =>
    change Block k ⊕ {u : V (stage k) // u ≠ z} at a b
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (ih a b (fun i h => inc (lo i) h))
      | inr b =>
        obtain ⟨i,j,p,q,x,y,d⟩ := wide k a
        have e : i = b.val := only_old x (inc (lo i) p)
        have f : j = b.val := only_old y (inc (lo j) q)
        exact False.elim (d (e.trans f.symm))
    | inr a =>
      cases b with
      | inl b => exact False.elim (inc (hi z) (.inr (.inr (.inl rfl))))
      | inr b =>
        have e : a.val = b.val := only_old a.property (inc (lo a.val) (.inr (.inl rfl)))
        exact congrArg Sum.inr (Subtype.ext e)

def Maximal (R : Type) [Scalar R] (S : V n → Prop) : Prop :=
  Closed S ∧ Free R S ∧ ∀ (T : V n → Prop) [DecidablePred T], Closed T → Free R T →
    (∀ i, S i → T i) → ∀ i, T i → S i

theorem block_maximal (R : Type) [Scalar R] (k : Nat) (a : Block k) :
    Maximal R (carrier k a) := by
  refine ⟨closed_block k a, free_of_compatible (blocks_compatible k a), ?_⟩
  intro T dt ct ft sub
  obtain ⟨b,e⟩ := (free_cells R k T ct).mp ft
  have eq := antichain k a b (fun i h => e i (sub i h))
  subst b; exact e

@[instance_reducible]
def carrier_dec : (k : Nat) → (a : Block k) → DecidablePred (carrier k a)
  | 0, _ => fun _ => isTrue True.intro
  | k+1, .inl a => fun i => by
    change V (.next (stage k)) at i
    cases i with
    | lo j => exact carrier_dec k a j
    | hi => exact isFalse id
  | k+1, .inr u => fun i => by
    change V (.next (stage k)) at i
    change Decidable (vertical u.val i)
    unfold vertical
    infer_instance

theorem maximal_code (R : Type) [Scalar R] (k : Nat)
    (S : V (stage k) → Prop) [DecidablePred S] (m : Maximal R S) :
    ∃ b : Block k, (∀ i, S i ↔ carrier k b i) ∧
      ∀ c : Block k, (∀ i, S i → carrier k c i) → b = c := by
  obtain ⟨b,sub⟩ := (free_cells R k S m.1).mp m.2.1
  have back := @m.2.2 (carrier k b) (carrier_dec k b) (closed_block k b)
    (free_of_compatible (blocks_compatible k b)) sub
  exact ⟨b,fun i => ⟨sub i,back i⟩,fun c h => antichain k b c (fun i p => h i (back i p))⟩

/-- A projective cell is contaminated iff it contains a contaminated projective line. -/
theorem ghost_filter (R : Type) [Scalar R] (S : V n → Prop) [DecidablePred S] (cl : Closed S) :
    (¬ Free R S) ↔ ∃ a b, a ≠ z ∧ b ≠ z ∧ a ≠ b ∧ (∀ i, line a b i → S i) ∧
      ¬ Free R (line a b) := by
  constructor
  · intro h
    obtain ⟨a,b,k,p,q,x,y,d,w⟩ := bad_column S (fun ok => h (free_of_compatible ok))
    refine ⟨a,b,x,y,d,?_,?_⟩
    · intro i hi
      rcases hi with e|e|e|e <;> subst i
      · have f := cl a a p p
        rw [self_add] at f; exact f
      · exact p
      · exact q
      · exact cl _ _ p q
    · intro f
      have g := (free_iff R (line a b)).mp f a b (.inr (.inl rfl)) (.inr (.inr (.inl rfl))) x y d k
      rw [w] at g
      revert g; cases chain b a k <;> intro hbad <;> cases hbad
  · intro t f
    obtain ⟨a,b,_,_,_,sub,h⟩ := t
    exact h (free_of_compatible (compatible_mono sub ((free_iff R S).mp f)))

end SedenionPG32.CD
