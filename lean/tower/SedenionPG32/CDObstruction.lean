import SedenionPG32.CDOrthogonal
namespace SedenionPG32.CD
open V
variable {n : Level}

/-- Distinct nonzero tails. The next doubling unit itself separates the products. -/
theorem independent {u v : V n} (a : u ≠ z) (b : v ≠ z) (d : u ≠ v) :
    (¬ Middle (lo u) (lo v) (hi z)) ∧ (¬ Middle (lo u) (hi v) (hi z)) ∧
    (¬ Middle (hi u) (lo v) (hi z)) ∧ (¬ Middle (hi u) (hi v) (hi z)) := by
  simp only [Middle, s, add, add_z, unitL, unitR, bar_z, imag b, skew a b d]
  cases s u v <;> decide

/-- The six ordered pairs of a vertical line. A second old direction suffices. -/
theorem dependent {u w : V n} (a : u ≠ z) (b : w ≠ z) (d : u ≠ w) :
    (¬ Middle (lo u) (hi z) (lo w)) ∧ (¬ Middle (lo u) (hi u) (lo w)) ∧
    (¬ Middle (hi z) (lo u) (lo w)) ∧ (¬ Middle (hi z) (hi u) (lo w)) ∧
    (¬ Middle (hi u) (lo u) (lo w)) ∧ (¬ Middle (hi u) (hi z) (lo w)) := by
  simp only [Middle, s, add, z_add, unitL, unitR, bar_z, imag a, imag b,
    imag (sum_ne d), (adj u w).1, (adj u w).2, skew a b d]
  cases s u w <;> decide

theorem second_direction (u : V (.next (.next n))) :
    ∃ w, w ≠ z ∧ u ≠ w := by
  by_cases e : u = hi z
  · exact ⟨lo (hi z), lo_ne (hi_ne _), by rw [e]; intro h; cases h⟩
  · exact ⟨hi z, hi_ne _, e⟩

/-- From dimension eight on, no two different imaginary basis units associate
    across every middle argument. A witness is produced by two case splits. -/
theorem obstruction {a b : V (.next (.next (.next n)))} (ha : a ≠ z) (hb : b ≠ z)
    (d : a ≠ b) : ∃ c, ¬ Middle a b c := by
  cases a with
  | lo u =>
    have hu : u ≠ z := fun e => ha (congrArg lo e)
    cases b with
    | lo v =>
      have hv : v ≠ z := fun e => hb (congrArg lo e)
      exact ⟨hi z, (independent hu hv (fun e => d (congrArg lo e))).1⟩
    | hi v =>
      obtain ⟨w, hw, dw⟩ := second_direction u
      by_cases hv : v = z
      · subst v; exact ⟨lo w, (dependent hu hw dw).1⟩
      by_cases f : u = v
      · subst v; exact ⟨lo w, (dependent hu hw dw).2.1⟩
      exact ⟨hi z, (independent hu hv f).2.1⟩
  | hi u =>
    cases b with
    | lo v =>
      have hv : v ≠ z := fun e => hb (congrArg lo e)
      obtain ⟨w, hw, dw⟩ := second_direction v
      by_cases hu : u = z
      · subst u; exact ⟨lo w, (dependent hv hw dw).2.2.1⟩
      by_cases f : u = v
      · subst u; exact ⟨lo w, (dependent hv hw dw).2.2.2.2.1⟩
      exact ⟨hi z, (independent hu hv f).2.2.1⟩
    | hi v =>
      have f : u ≠ v := fun e => d (congrArg hi e)
      by_cases hu : u = z
      · subst u
        obtain ⟨w, hw, dw⟩ := second_direction v
        exact ⟨lo w, (dependent (Ne.symm f) hw dw).2.2.2.1⟩
      by_cases hv : v = z
      · subst v
        obtain ⟨w, hw, dw⟩ := second_direction u
        exact ⟨lo w, (dependent hu hw dw).2.2.2.2.2⟩
      exact ⟨hi z, (independent hu hv f).2.2.2⟩

theorem mixed_rigidity {a b : V (.next (.next (.next n)))} (ha : a ≠ z) (hb : b ≠ z) :
    Anti (lo a) (hi b) ↔ a = b := by
  constructor
  · intro h
    by_cases d : a = b
    · exact d
    obtain ⟨c, hc⟩ := obstruction hb ha (Ne.symm d)
    exact False.elim (hc ((mixed_iff a b ha).mp h c))
  · intro e; subst b; exact vertical_side ha

end SedenionPG32.CD
