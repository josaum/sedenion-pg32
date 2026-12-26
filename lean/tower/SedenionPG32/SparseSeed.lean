import SedenionPG32.SparseSplit

-- Recursive index families reduce across stages during elaboration.
set_option backward.isDefEq.respectTransparency false

namespace SedenionPG32.CD.Sparse
open V
variable {n : Level}

/-- Two masks are compared only on imaginary axes. -/
def Same (S T : V n → Prop) := ∀ i, i ≠ z → (S i ↔ T i)

abbrev Direction (k : Nat) := {u : V (stage k) // u ≠ z}

/-- Seven bits, numbered by the seven imaginary octonion axes. -/
def raw (v : V (stage 4)) (i : V (stage 0)) : Prop :=
  ((index v >>> (index i).pred) % 2) = 1

def seed (v : Direction 4) := raw v.val

def put (t : Bool) (u : V n) : V (.next n) := if t then hi u else lo u

def pack7 (a b c d e f g : Bool) : V (stage 4) :=
  put g (put f (put e (put d (put c (put b (put a pt))))))

set_option maxHeartbeats 4000000 in
theorem unpack7 : ∀ a b c d e f g : Bool,
    Same (pattern3 a b c d e f g) (raw (pack7 a b c d e f g)) := by
  unfold Same raw pattern3
  decide +kernel

/-- Reconstruct each of the 128 masks once. Extensional uniqueness now
    follows by congruence on its seven bits without a search over pairs. -/
theorem rawUnique : ∀ v w : V (stage 4), Same (raw v) (raw w) → v = w := by
  let read := fun (v : V (stage 4)) (i : V (stage 0)) =>
    decide (((index v >>> (index i).pred) % 2) = 1)
  let rebuild := fun v => pack7
    (read v (lo (lo (hi pt)))) (read v (lo (hi (lo pt)))) (read v (lo (hi (hi pt))))
    (read v (hi (lo (lo pt)))) (read v (hi (lo (hi pt)))) (read v (hi (hi (lo pt)))) (read v (hi (hi (hi pt))))
  have undo : ∀ v, rebuild v = v := by unfold rebuild read; decide +kernel
  intro v w h
  have e : ∀ i, i ≠ z → read v i = read w i := by
    intro i d
    have t := h i d
    unfold read
    unfold raw at t
    by_cases p : ((index v >>> (index i).pred) % 2) = 1
    · exact (decide_eq_true p).trans (decide_eq_true (t.mp p)).symm
    · exact (decide_eq_false p).trans (decide_eq_false (fun u => p (t.mpr u))).symm
  apply Eq.trans (undo v).symm
  apply Eq.trans _ (undo w)
  unfold rebuild
  rw [e (lo (lo (hi pt))) (by decide),
      e (lo (hi (lo pt))) (by decide),
      e (lo (hi (hi pt))) (by decide),
      e (hi (lo (lo pt))) (by decide),
      e (hi (lo (hi pt))) (by decide),
      e (hi (hi (lo pt))) (by decide),
      e (hi (hi (hi pt))) (by decide)]

theorem seedActive (v : Direction 4) : Active (seed v) := by
  have h : ∀ u : V (stage 4), u ≠ z → Active (raw u) := by
    unfold Active raw
    decide +kernel
  exact h v.val v.property

theorem seedCover (S : V (stage 0) → Prop) [DecidablePred S] (h : Active S) :
    ∃ w : Direction 4, Same S (seed w) := by
  let bit := fun i => decide (S i)
  let a := bit (lo (lo (hi pt)))
  let b := bit (lo (hi (lo pt)))
  let c := bit (lo (hi (hi pt)))
  let d := bit (hi (lo (lo pt)))
  let e := bit (hi (lo (hi pt)))
  let f := bit (hi (hi (lo pt)))
  let g := bit (hi (hi (hi pt)))
  let v := pack7 a b c d e f g
  have t : ∀ i, S i ↔ bit i = true := fun _ => ⟨fun p => decide_eq_true p, of_decide_eq_true⟩
  have s : Same S (pattern3 a b c d e f g) := by
    intro i di
    cases i with
    | lo x =>
      cases x with
      | lo y =>
        cases y with
        | lo r => cases r; exact False.elim (di rfl)
        | hi r => cases r; exact t (lo (lo (hi pt)))
      | hi y =>
        cases y with
        | lo r => cases r; exact t (lo (hi (lo pt)))
        | hi r => cases r; exact t (lo (hi (hi pt)))
    | hi x =>
      cases x with
      | lo y =>
        cases y with
        | lo r => cases r; exact t (hi (lo (lo pt)))
        | hi r => cases r; exact t (hi (lo (hi pt)))
      | hi y =>
        cases y with
        | lo r => cases r; exact t (hi (hi (lo pt)))
        | hi r => cases r; exact t (hi (hi (hi pt)))
  have eq : Same S (raw v) := fun i di => (s i di).trans (unpack7 a b c d e f g i di)
  have nz : v ≠ z := by
    obtain ⟨i,u,di⟩ := h
    have yes := (eq i di).mp u
    intro zero
    have no : ∀ j : V (stage 0), ¬ raw z j := by unfold raw; decide +kernel
    rw [zero] at yes
    exact no i yes
  exact ⟨⟨v,nz⟩,eq⟩
end SedenionPG32.CD.Sparse
