import SedenionPG32.CDEnumeration
namespace SedenionPG32.CD
open V

/-- At a doubling, keep old cells, add every upper point and every new vertical line. -/
def Cell : Nat → Type
  | 0 => Fin 15
  | k+1 => Cell k ⊕ (V (stage k) ⊕ {u : V (stage k) // u ≠ z})

def point {n : Level} (a : V n) (i : V (.next n)) : Prop := i = z ∨ i = hi a

def cell : (k : Nat) → Cell k → V (stage k) → Prop
  | 0, i => baseCell i
  | k+1, .inl b => old (cell k b)
  | _+1, .inr (.inl a) => point a
  | _+1, .inr (.inr u) => vertical u.val

theorem cell_sound (k : Nat) (b : Cell k) :
    Closed (cell k b) ∧ Active (cell k b) ∧ Compatible (cell k b) := by
  induction k with
  | zero =>
    exact ⟨(base_properties.1 b).1, (base_properties.1 b).2,
      compatible_mono (fun _ _ => True.intro) octonions⟩
  | succ k ih =>
    change Cell k ⊕ (V (stage k) ⊕ {u : V (stage k) // u ≠ z}) at b
    rcases b with b|a|u
    · obtain ⟨cl,⟨i,p,h⟩,ok⟩ := ih b
      refine ⟨?_, ⟨lo i,p,lo_ne h⟩, (absolute _).mpr ok⟩
      intro x y f g
      change V (.next (stage k)) at x y
      cases x with
      | hi => exact False.elim f
      | lo x =>
        cases y with
        | hi => exact False.elim g
        | lo y => exact cl x y f g
    · refine ⟨?_,⟨hi a,.inr rfl,hi_ne _⟩,?_⟩
      · intro i j x y
        change point a i at x
        change point a j at y
        rcases x with e|e <;> subst i
        · erw [z_add]; exact y
        rcases y with f|f <;> subst j
        · erw [add_z]; exact Or.inr rfl
        · erw [self_add]; exact Or.inl rfl
      · intro i j x y di dj e
        change point a i at x
        change point a j at y
        exact False.elim (e ((x.resolve_left di).trans (y.resolve_left dj).symm))
    · exact ⟨closed_vertical _, ⟨hi z,.inr (.inr (.inl rfl)),hi_ne _⟩,vertical_compatible u.property⟩

theorem cell_distinct (k : Nat) (a b : Cell k) (h : ∀ i, cell k a i ↔ cell k b i) :
    a = b := by
  induction k with
  | zero => exact base_properties.2 a b h
  | succ k ih =>
    change Cell k ⊕ (V (stage k) ⊕ {u : V (stage k) // u ≠ z}) at a b
    rcases a with a|a|a <;> rcases b with b|b|b
    · exact congrArg Sum.inl (ih a b (fun i => h (lo i)))
    · exact False.elim ((h (hi b)).mpr (.inr rfl))
    · exact False.elim ((h (hi z)).mpr (.inr (.inr (.inl rfl))))
    · exact False.elim ((h (hi a)).mp (.inr rfl))
    · have p : point b (hi a) := (h (hi a)).mp (.inr rfl)
      have e := hi.inj (p.resolve_left (hi_ne a))
      subst b; rfl
    · have p : point a (lo b.val) := (h (lo b.val)).mpr (.inr (.inl rfl))
      have e := p.resolve_left (lo_ne b.property); cases e
    · exact False.elim ((h (hi z)).mp (.inr (.inr (.inl rfl))))
    · have p : point b (lo a.val) := (h (lo a.val)).mp (.inr (.inl rfl))
      have e := p.resolve_left (lo_ne a.property); cases e
    · have p : vertical b.val (lo a.val) := (h (lo a.val)).mp (.inr (.inl rfl))
      have e : a = b := Subtype.ext (only_old a.property p)
      subst b; rfl

theorem cell_complete (k : Nat) (S : V (stage k) → Prop) [d : DecidablePred S]
    (cl : Closed S) (ac : Active S) (ok : Compatible S) :
    ∃ b : Cell k, ∀ i, S i ↔ cell k b i := by
  induction k with
  | zero => exact encode_base S cl ac
  | succ k ih =>
    have sz := include_zero cl ac
    cases @scan (stage k) (fun a => ¬ S (hi a)) (fun a => by letI := d (hi a); exact inferInstance) with
    | inl outside =>
      let T : V (stage k) → Prop := fun i => S (lo i)
      have low : ∀ i, S i ↔ old T i := by
        intro i
        change V (.next (stage k)) at i
        cases i with
        | lo => exact Iff.rfl
        | hi a => exact ⟨outside a,False.elim⟩
      have ct : Closed T := fun i j a b => cl (lo i) (lo j) a b
      have ot : Compatible T :=
        (absolute T).mp (compatible_mono (fun i => (low i).mpr) ok)
      have at' : Active T := by
        obtain ⟨i,p,h⟩ := ac
        change V (.next (stage k)) at i
        cases i with
        | hi i => exact False.elim (outside i p)
        | lo i => exact ⟨i,p,fun e => h (congrArg lo e)⟩
      obtain ⟨b,eq⟩ := @ih T (fun i => d (lo i)) ct at' ot
      refine ⟨Sum.inl b,?_⟩
      intro i
      change V (.next (stage k)) at i
      cases i with
      | lo a => exact eq a
      | hi a => exact low (hi a)
    | inr counter =>
      obtain ⟨a,t⟩ := counter
      have pa : S (hi a) := by
        cases d (hi a) with
        | isTrue p => exact p
        | isFalse q => exact False.elim (t q)
      cases @scan (stage k) (fun u => S (lo u) → u = z) (fun u => by letI := d (lo u); exact inferInstance) with
      | inl none =>
        refine ⟨Sum.inr (Sum.inl a),?_⟩
        intro i
        change S i ↔ point a i
        constructor
        · intro p
          change V (.next (stage k)) at i
          cases i with
          | lo u => exact .inl (congrArg lo (none u p))
          | hi u =>
            have q := none (a ⊹ u) (cl _ _ pa p)
            have e := cancel a u
            rw [q,add_z] at e
            exact .inr (congrArg hi e.symm)
        · intro p; rcases p with e|e <;> subst i
          · exact sz
          · exact pa
      | inr counter =>
        obtain ⟨u,t'⟩ := counter
        have pu : S (lo u) := by
          cases d (lo u) with
          | isTrue p => exact p
          | isFalse q => exact False.elim (t' (fun p => False.elim (q p)))
        have du : u ≠ z := fun e => t' (fun _ => e)
        have ptop : S (hi z) := by
          by_cases da : a = z
          · subst a; exact pa
          have e := (mixed_rigidity du da).mp
            (ok _ _ pu pa (lo_ne du) (hi_ne a) (by intro e; cases e))
          subst a
          have q : S (hi (u ⊹ u)) := cl _ _ pu pa
          erw [self_add] at q; exact q
        have qu : S (hi u) := by
          have w : S (hi (u ⊹ z)) := cl _ _ pu ptop
          erw [add_z] at w; exact w
        refine ⟨Sum.inr (Sum.inr ⟨u,du⟩),?_⟩
        intro i
        refine ⟨forced_vertical cl ok qu du i,?_⟩
        intro p
        change vertical u i at p
        rcases p with e|e|e|e <;> subst i
        · exact sz
        · exact pu
        · exact ptop
        · exact qu

/-- Nontrivial coordinate cells, with a unique code and equality tested pointwise. -/
theorem unique_cell (R : Type) [Scalar R] (k : Nat)
    (S : V (stage k) → Prop) [DecidablePred S] (cl : Closed S) (ac : Active S) :
    Free R S ↔ ∃ b : Cell k, (∀ i, S i ↔ cell k b i) ∧
      ∀ c : Cell k, (∀ i, S i ↔ cell k c i) → c = b := by
  constructor
  · intro f
    obtain ⟨b,e⟩ := cell_complete k S cl ac ((free_iff R S).mp f)
    exact ⟨b,e,fun c h => cell_distinct k c b (fun i => (h i).symm.trans (e i))⟩
  · intro t
    obtain ⟨b,e,_⟩ := t
    exact free_of_compatible (compatible_mono (fun i => (e i).mp) (cell_sound k b).2.2)

end SedenionPG32.CD
