import SedenionPG32.CDCensus
namespace SedenionPG32.CD
open V
variable {n : Level}

/-- The full binary span of two distinct nonzero vectors, including the origin. -/
def IsLine (S : V n → Prop) :=
  ∃ a b : V n, a ≠ z ∧ b ≠ z ∧ a ≠ b ∧ ∀ i, S i ↔ line a b i

theorem line_low (a b i : V n) : line (lo a) (lo b) (lo i) ↔ line a b i := by
  constructor
  · intro p; rcases p with e | e | e | e
    · exact .inl (lo.inj e)
    · exact .inr (.inl (lo.inj e))
    · exact .inr (.inr (.inl (lo.inj e)))
    · exact .inr (.inr (.inr (lo.inj e)))
  · intro p; rcases p with e | e | e | e
    · exact .inl (congrArg lo e)
    · exact .inr (.inl (congrArg lo e))
    · exact .inr (.inr (.inl (congrArg lo e)))
    · exact .inr (.inr (.inr (congrArg lo e)))

theorem old_line (S : V n → Prop) : IsLine (old S) ↔ IsLine S := by
  constructor
  · intro t
    obtain ⟨a,b,h,g,d,e⟩ := t
    have x := (e a).mpr (.inr (.inl rfl))
    have y := (e b).mpr (.inr (.inr (.inl rfl)))
    cases a with
    | hi => exact False.elim x
    | lo a =>
      cases b with
      | hi => exact False.elim y
      | lo b =>
        exact ⟨a,b,fun q => h (congrArg lo q),fun q => g (congrArg lo q),
          fun q => d (congrArg lo q),fun i => (e (lo i)).trans (line_low a b i)⟩
  · intro t
    obtain ⟨a,b,h,g,d,e⟩ := t
    refine ⟨lo a,lo b,lo_ne h,lo_ne g,fun q => d (lo.inj q),?_⟩
    intro i
    cases i with
    | lo i => exact (e i).trans (line_low a b i).symm
    | hi i =>
      refine ⟨False.elim,?_⟩
      intro u
      rcases u with f|f|f|f <;> cases f

theorem vertical_line {u : V n} (d : u ≠ z) : IsLine (vertical u) := by
  refine ⟨lo u,hi (@z n),lo_ne d, hi_ne (@z n),?_,?_⟩
  · intro e; cases e
  intro i
  have e : lo u ⊹ hi z = hi u := congrArg hi (add_z u)
  unfold line; rw [e]; exact Iff.rfl

theorem point_not_line (u : V n) : ¬ IsLine (point u) := by
  intro t
  obtain ⟨a,b,h,g,d,e⟩ := t
  have x := (e a).mpr (.inr (.inl rfl))
  have y := (e b).mpr (.inr (.inr (.inl rfl)))
  exact d ((x.resolve_left h).trans (y.resolve_left g).symm)

/- The seven Fano lines are exactly base codes 7 through 13. -/
set_option maxHeartbeats 4000000 in
theorem base_lines (i : Fin 15) :
    IsLine (baseCell i) ↔ 7 ≤ i.val ∧ i.val < 14 := by
  revert i; unfold IsLine line baseCell; decide +kernel

def LineCode : Nat → Type
  | 0 => Fin 7
  | k+1 => LineCode k ⊕ {u : V (stage k) // u ≠ z}

def inCells : (k : Nat) → LineCode k → Cell k
  | 0, i => (⟨i.val+7,Nat.lt_of_lt_of_le (Nat.add_lt_add_right i.isLt 7) (by decide)⟩ : Fin 15)
  | k+1, .inl a => Sum.inl (inCells k a)
  | _+1, .inr u => Sum.inr (Sum.inr u)

theorem lines_injective (k : Nat) (a b : LineCode k) (e : inCells k a = inCells k b) : a = b := by
  induction k with
  | zero =>
    change Fin 7 at a b
    have p : a.val+7 = b.val+7 := congrArg (@Fin.val 15) e
    exact Fin.ext ((erase_right a.val 7).symm.trans ((congrArg (·-7) p).trans (erase_right b.val 7)))
  | succ k ih =>
    change LineCode k ⊕ {u : V (stage k) // u ≠ z} at a b
    cases a <;> cases b
    · exact congrArg Sum.inl (ih _ _ (Sum.inl.inj e))
    · cases e
    · cases e
    · exact congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj e))

theorem lines_sound (k : Nat) (a : LineCode k) : IsLine (cell k (inCells k a)) := by
  induction k with
  | zero =>
    change Fin 7 at a
    exact (base_lines _).mpr ⟨Nat.le_add_left _ _,Nat.add_lt_add_right a.isLt 7⟩
  | succ k ih =>
    change LineCode k ⊕ {u : V (stage k) // u ≠ z} at a
    cases a with
    | inl a => exact (old_line _).mpr (ih a)
    | inr u => exact vertical_line u.property

theorem lines_complete (k : Nat) (c : Cell k) (h : IsLine (cell k c)) :
    ∃ a : LineCode k, inCells k a = c := by
  induction k with
  | zero =>
    change Fin 15 at c
    obtain ⟨a,b⟩ := (base_lines c).mp h
    obtain ⟨i,e⟩ := Nat.le.dest a
    rw [← e] at b
    have d : i < 7 := Nat.lt_of_add_lt_add_left (n:=7) b
    exact ⟨(⟨i,d⟩ : Fin 7),Fin.ext ((Nat.add_comm i 7).trans e)⟩
  | succ k ih =>
    change Cell k ⊕ (V (stage k) ⊕ {u : V (stage k) // u ≠ z}) at c
    rcases c with c|p|u
    · obtain ⟨a,e⟩ := ih c ((old_line _).mp h)
      exact ⟨Sum.inl a,congrArg Sum.inl e⟩
    · exact False.elim (point_not_line p h)
    · exact ⟨Sum.inr u,rfl⟩

theorem line_census (k : Nat) : Size (LineCode k) (2^(k+3) - (k+3) + 2) := by
  have e : 2^(k+3) - (k+3) + 2 = blocks k + 6 := by
    rw [← block_invariant,erase_right]
  rw [e]
  clear e
  induction k with
  | zero => exact ⟨@Fin.val 7, fun i => i.isLt, fun _ _ h => Fin.ext h, fun i h => ⟨⟨i,h⟩,rfl⟩⟩
  | succ k ih =>
    rw [blocks,Nat.add_right_comm _ _ 6]
    exact ih.sum (punctured k)

theorem unique_line (R : Type) [Scalar R] (k : Nat) (S : V (stage k) → Prop)
    [DecidablePred S] (l : IsLine S) :
    Free R S ↔ ∃ a : LineCode k, (∀ i, S i ↔ cell k (inCells k a) i) ∧
      ∀ b : LineCode k, (∀ i, S i ↔ cell k (inCells k b) i) → b = a := by
  obtain ⟨x,y,dx,dy,d,h⟩ := l
  have c : Closed S := fun i j p q => (h _).mpr
    (line_closed x y i j ((h i).mp p) ((h j).mp q))
  have s : Active S := ⟨x,(h x).mpr (.inr (.inl rfl)),dx⟩
  constructor
  · intro f
    obtain ⟨z,e,t⟩ := (unique_cell R k S c s).mp f
    have lz : IsLine (cell k z) := ⟨x,y,dx,dy,d,fun i => (e i).symm.trans (h i)⟩
    obtain ⟨a,ea⟩ := lines_complete k z lz
    subst z
    exact ⟨a,e,fun b hb => lines_injective k b a (t _ hb)⟩
  · intro p
    obtain ⟨a,h',_⟩ := p
    exact free_of_compatible (compatible_mono (fun i => (h' i).mp) (cell_sound k _).2.2)

end SedenionPG32.CD
