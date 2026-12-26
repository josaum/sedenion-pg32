import SedenionPG32.CDSmall

/- A dimension-free lower bound on the size of a violating packing. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive

variable {k p n m : Nat} {l : Level}

theorem capLeft {P Q : V l → Prop} (h : Across P Q p) : AtMost P p := by
  intro a t
  exact h P (fun _ => False) a 0 (fun _ u => u) (fun _ u => False.elim u)
    (fun _ _ _ u => u) t (vac _)

theorem numerals : ∀ p a b : Fin 5, 2 ≤ p.val → a.val < p.val → b.val < p.val →
    price a.val + price b.val ≤ price p.val ∨
    (p.val = 4 ∧ a.val = 3) ∨ (p.val = 4 ∧ b.val = 3) := by
  decide +kernel

theorem combine (ih : Low k) {P Q : V (stage k) → Prop} [DecidablePred P] [DecidablePred Q]
    (h : Across P Q p) (b : 2 ≤ p) (u : p ≤ 4) : Bridge P Q (price p) := by
  obtain ⟨a,v⟩ := peak (capLeft h)
  obtain ⟨c,w⟩ := peak (capLeft (reverse h))
  have d := capLeft h a v.1
  have e := capLeft (reverse h) c w.1
  by_cases x : a = p
  · subst a; exact full ih h u v.1
  by_cases y : c = p
  · subst c; exact swap (full ih (reverse h) u w.1)
  have g := numerals ⟨p,Nat.lt_succ_of_le u⟩ ⟨a,Nat.lt_succ_of_le (Nat.le_trans d u)⟩
    ⟨c,Nat.lt_succ_of_le (Nat.le_trans e u)⟩ b (Nat.lt_of_le_of_ne d x) (Nat.lt_of_le_of_ne e y)
  change price a + price c ≤ price p ∨ (p = 4 ∧ a = 3) ∨ (p = 4 ∧ c = 3) at g
  rcases g with j|⟨j,r⟩|⟨j,r⟩
  · exact separate (ih P a (Nat.le_trans d u) v.2) (ih Q c (Nat.le_trans e u) w.2) j
  · subst p; subst a; exact threeFour ih h v
  subst p; subst c; exact swap (threeFour ih (reverse h) w)

theorem low (k : Nat) : Low k := by
  induction k with
  | zero =>
    intro S d p _ h
    cases p with
    | zero => exact zeroFits h
    | succ v =>
      have e : 1 ≤ price (v+1) := by
        unfold price; split <;> exact Nat.zero_lt_succ _
      exact ⟨1,e,bands 0 S⟩
  | succ k ih =>
    intro S d p u h
    cases p with
    | zero => exact zeroFits h
    | succ v =>
      cases v with
      | zero => exact oneFits h
      | succ v =>
        have e : 1 ≤ price (v+1+1) := by
          unfold price; split <;> exact Nat.zero_lt_succ _
        exact fromBridge e (combine ih (coupled h) (Nat.succ_le_succ (Nat.zero_lt_succ _)) u)

theorem smallRatio {S : V (stage k) → Prop} [DecidablePred S]
    (t : Minimum S n) (a : Maximum S m) (u : m ≤ 4) : 3*n ≤ 4*m := by
  obtain ⟨c,w,h⟩ := low k S m u a.2
  have num : ∀ j : Fin 5, 3 * price j.val ≤ 4 * j.val := by decide +kernel
  exact Nat.le_trans (Nat.mul_le_mul_left 3 (Nat.le_trans (t.2 _ h) w))
    (num ⟨m,Nat.lt_succ_of_le u⟩)

theorem smallStage {S : V (stage k) → Prop} [DecidablePred S]
    (t : Minimum S n) (a : Maximum S m) (u : k ≤ 2) : 3*n ≤ 4*m := by
  have lim : ∀ j : Fin 3, 2^j.val ≤ 4 := by decide +kernel
  exact smallRatio t a (Nat.le_trans (weak a.1 (bands k S)) (lim ⟨k,Nat.lt_succ_of_le u⟩))

end SedenionPG32.CD.Ratio
