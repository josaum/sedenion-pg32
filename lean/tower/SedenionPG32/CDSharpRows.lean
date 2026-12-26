import SedenionPG32.CDStability

/- Row interpretation and attaining examples. A row is a high prefix
   with the three low bits free. An empty row is allowed. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive Passes

variable {k n m : Nat} {S : V (stage k) → Prop} [DecidablePred S]

attribute [local instance] SedenionPG32.CD.exFin

def atLabel : (k : Nat) → Tag k → A → V (stage k)
  | 0, _, i => i
  | k+1, lo t, i => lo (atLabel k t i)
  | k+1, hi t, i => hi (atLabel k t i)

def row (k : Nat) (S : V (stage k) → Prop) (t : Tag k) (i : A) := S (atLabel k t i)

instance rowDec (k : Nat) (S : V (stage k) → Prop) [DecidablePred S] (t : Tag k) :
    DecidablePred (row k S t) := fun i => inferInstanceAs (Decidable (S (atLabel k t i)))

theorem rowTest (k : Nat) (S : V (stage k) → Prop) [DecidablePred S] :
    TwoRows k S ↔ ∀ t, Plain (row k S t) ∧ setSize (row k S t) ≤ 2 := by
  induction k with
  | zero =>
    rw [TwoRows]
    exact ⟨fun h _ => h,fun h => h pt⟩
  | succ k ih =>
    rw [TwoRows]
    constructor
    · intro h t
      change V (.next (level k)) at t
      cases t with
      | lo t => exact (ih _).mp h.1 t
      | hi t => exact (ih _).mp h.2 t
    intro h
    exact ⟨(ih _).mpr (fun t => h (lo t)),(ih _).mpr (fun t => h (hi t))⟩

def pattern7 (b : Bool) (x : V (stage 2)) := ∃ i, seed b i = x

instance patternDec (b : Bool) : DecidablePred (pattern7 b) := by
  intro x; unfold pattern7; infer_instance

theorem thinPattern (b : Bool) : TwoRows 2 (pattern7 b) := by
  apply (rowTest _ _).mpr
  unfold Plain row pattern7
  revert b
  decide +kernel

def sectionAt (d r : Nat) (S : V (stage (d+r)) → Prop) (t : Tag r) (i : V (stage d)) :=
  S (attach d r t i)

instance sectionDec (d r : Nat) (S : V (stage (d+r)) → Prop) [DecidablePred S] (t : Tag r) :
    DecidablePred (sectionAt d r S t) := fun i => inferInstanceAs (Decidable (S (attach d r t i)))

theorem sections (d r : Nat) (P : V (stage (d+r)) → Prop) [DecidablePred P]
    (h : ∀ t, TwoRows d (sectionAt d r P t)) : TwoRows (d+r) P := by
  induction r with
  | zero => exact h pt
  | succ r ih =>
    change TwoRows ((d+r)+1) P
    rw [TwoRows]
    exact ⟨ih (left P) (fun t => h (lo t)),ih (right P) (fun t => h (hi t))⟩

theorem demandThin (r : Nat) : TwoRows (2+r) (demand r) := by
  apply sections
  intro t
  apply twoRowsSub (thinPattern (parity t))
  rintro x ⟨v,i,e⟩
  obtain ⟨a,b⟩ := (attachEq v t _ _).mp e
  subst v
  exact ⟨i,b⟩

theorem thinSharp (r : Nat) :
    TwoRows (2+r) (demand r) ∧ Minimum (demand r) (4*2^r) ∧ Maximum (demand r) (3*2^r) :=
  ⟨demandThin r,gap r⟩

end SedenionPG32.CD.Ratio
