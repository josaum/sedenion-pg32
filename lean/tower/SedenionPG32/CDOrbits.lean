import SedenionPG32.CDGL

namespace SedenionPG32.CD.GL
open V

def Moves (g : GL) (k : Nat) (a b : Cell k) :=
  ∀ i, cell k a i ↔ cell k b (g.act k i)
def Orbit (k : Nat) (a b : Cell k) := ∃ g : GL, g.Moves k a b

theorem reverse {g : GL} {k : Nat} {a b : Cell k} (h : g.Moves k a b) :
    g.inv.Moves k b a := by
  intro x
  have t := h (g.inv.act k x)
  rw [g.redo] at t
  exact t.symm

theorem compose {g h : GL} {k : Nat} {a b c : Cell k} (p : g.Moves k b c)
    (q : h.Moves k a b) : (g.comp h).Moves k a c := by
  intro x
  rw [action]
  exact (q x).trans (p _)

theorem unique_image {g : GL} {k : Nat} {a b c : Cell k} (p : g.Moves k a b)
    (q : g.Moves k a c) : b = c := by
  apply cell_distinct
  intro x
  exact ((reverse p) x).trans (((reverse q) x).symm)

def rank (a : Fin 15) : Fin 3 := if a.val < 7 then ⟨0,by decide⟩ else if a.val < 14 then ⟨1,by decide⟩ else ⟨2,by decide⟩
def Whole (a : Fin 15) := ∀ i, baseCell a i
def Single (a : Fin 15) :=
  ∀ i j, baseCell a i → baseCell a j → i ≠ z → j ≠ z → i = j

theorem whole {g : GL} {a b : Fin 15} (h : g.Moves 0 a b) (u : Whole b) :
    Whole a := fun i => (h i).mpr (u _)

theorem single {g : GL} {a b : Fin 15} (h : g.Moves 0 a b) (u : Single b) :
    Single a := fun i j p q d e => g.inj (u _ _ ((h i).mp p) ((h j).mp q) (g.nz d) (g.nz e))

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

instance decWhole (i : Fin 15) : Decidable (Whole i) := by unfold Whole baseCell; infer_instance
instance decSingle (i : Fin 15) : Decidable (Single i) := by unfold Single baseCell; infer_instance

theorem ranks : ∀ a b : Fin 15, (Whole a ↔ Whole b) → (Single a ↔ Single b) →
    rank a = rank b := by
  decide +kernel

theorem same_rank : ∀ a b : Fin 15, rank a = rank b →
    ∃ u : A, ∀ x : A, baseCell a x ↔ baseCell b ((power (index u)).f x) := by
  unfold baseCell
  decide +kernel

def Label : Nat → Type
  | 0 => Fin 3
  | k+1 => Label k ⊕ (Tag k ⊕ {t : Tag k // t ≠ z})

def label : (k : Nat) → Cell k → Label k
  | 0, i => rank i
  | k+1, .inl a => .inl (label k a)
  | k+1, .inr (.inl x) => .inr (.inl (tag k x))
  | k+1, .inr (.inr x) => .inr (.inr ⟨tag k x.val, fun e => x.property ((tag_zero k _).mp e)⟩)

theorem move_old {g : GL} {k : Nat} {a b : Cell k} (h : g.Moves k a b) :
    g.Moves (k+1) (.inl a) (.inl b) := by
  intro i
  change V (.next (stage k)) at i
  cases i with
  | lo i => exact h i
  | hi i => exact Iff.rfl

theorem move_point {g : GL} {k : Nat} {x y : V (stage k)} (h : g.act k x = y) :
    g.Moves (k+1) (.inr (.inl x)) (.inr (.inl y)) := by
  subst y
  intro i
  change (i = z ∨ i = hi x) ↔ (g.act (k+1) i = z ∨ g.act (k+1) i = g.act (k+1) (hi x))
  exact ⟨fun t => t.elim (fun e => .inl ((congrArg _ e).trans (g.fixes _)))
    (fun e => .inr (congrArg _ e)), fun t => t.elim
    (fun e => .inl (g.inj (e.trans (g.fixes _).symm))) (fun e => .inr (g.inj e))⟩

theorem move_line {g : GL} {k : Nat} {x y : {i : V (stage k) // i ≠ z}}
    (h : g.act k x.val = y.val) :
    g.Moves (k+1) (.inr (.inr x)) (.inr (.inr y)) := by
  intro i
  change vertical x.val i ↔ vertical y.val (g.act (k+1) i)
  unfold vertical
  have hz : g.act (k+1) (hi z) = hi z := congrArg hi (g.fixes k)
  have hl : g.act (k+1) (lo x.val) = lo y.val := congrArg lo h
  have hh : g.act (k+1) (hi x.val) = hi y.val := congrArg hi h
  have eqv : ∀ a b, g.act (k+1) a = b → (i = a ↔ g.act (k+1) i = b) :=
    fun _ _ e => ⟨fun t => (congrArg _ t).trans e,fun t => g.inj (t.trans e.symm)⟩
  exact or_congr (eqv _ _ (g.fixes _)) (or_congr (eqv _ _ hl)
    (or_congr (eqv _ _ hz) (eqv _ _ hh)))

/-- Existence for every matrix, with no choice function on the group. -/
theorem image (g : GL) (k : Nat) (a : Cell k) : ∃ b, g.Moves k a b := by
  induction k with
  | zero =>
    change Fin 15 at a
    let S := fun x : A => baseCell a (g.inv.act 0 x)
    letI : DecidablePred S := fun x => by unfold S baseCell; infer_instance
    obtain ⟨cl,⟨x,p,d⟩⟩ := base_properties.1 a
    have s : Closed S := by
      intro i j u v
      unfold S; rw [linear]; exact cl _ _ u v
    have e : Active S := ⟨g.act 0 x,by unfold S; rw [undo]; exact p,g.nz d⟩
    obtain ⟨b,h⟩ := encode_base S s e
    refine ⟨b,fun i => ?_⟩
    have t := h (g.act 0 i)
    unfold S at t; rw [undo] at t
    exact t
  | succ k ih =>
    change Cell k ⊕ (V (stage k) ⊕ {u : V (stage k) // u ≠ z}) at a
    rcases a with a|x|x
    · obtain ⟨b,h⟩ := ih a; exact ⟨_,move_old h⟩
    · exact ⟨_,move_point (g:=g) (k:=k) (x:=x) rfl⟩
    · exact ⟨_,move_line (g:=g) (k:=k) (x:=x) (y:=⟨_,g.nz x.property⟩) rfl⟩

theorem invariant (g : GL) (k : Nat) (a b : Cell k) (h : g.Moves k a b) :
    label k a = label k b := by
  induction k with
  | zero =>
    change Fin 15 at a b
    exact ranks a b ⟨whole (reverse h), whole h⟩ ⟨single (reverse h),single h⟩
  | succ k ih =>
    change Cell k ⊕ (V (stage k) ⊕ {u : V (stage k) // u ≠ z}) at a
    rcases a with a|x|x
    · obtain ⟨c,p⟩ := g.image k a
      have e := unique_image h (move_old p)
      subst b; exact congrArg Sum.inl (ih _ _ p)
    · have e := unique_image h (move_point (g:=g) (k:=k) (x:=x) rfl)
      subst b; exact congrArg (fun u => Sum.inr (Sum.inl u)) (g.tags k x).symm
    · have e := unique_image h (move_line (g:=g) (k:=k) (x:=x) (y:=⟨_,g.nz x.property⟩) rfl)
      subst b; exact congrArg (fun u => Sum.inr (Sum.inr u)) (Subtype.ext (g.tags k x.val).symm)

theorem orbits (k : Nat) (a b : Cell k) : Orbit k a b ↔ label k a = label k b := by
  constructor
  · rintro ⟨g,h⟩; exact invariant g k a b h
  intro e
  induction k with
  | zero =>
    obtain ⟨u,h⟩ := same_rank a b e
    exact ⟨power (index u),h⟩
  | succ k ih =>
    change Cell k ⊕ (V (stage k) ⊕ {u : V (stage k) // u ≠ z}) at a b
    rcases a with a|a|a <;> rcases b with b|b|b
    · obtain ⟨g,h⟩ := ih a b (Sum.inl.inj e); exact ⟨g,move_old h⟩
    · cases e
    · cases e
    · cases e
    · obtain ⟨g,h⟩ := tag_complete k a b (Sum.inl.inj (Sum.inr.inj e))
      exact ⟨g,move_point h⟩
    · cases e
    · cases e
    · cases e
    · obtain ⟨g,h⟩ := tag_complete k a.val b.val (congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj e)))
      exact ⟨g,move_line h⟩
end SedenionPG32.CD.GL
