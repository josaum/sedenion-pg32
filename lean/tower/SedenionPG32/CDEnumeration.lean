import SedenionPG32.CDCount
namespace SedenionPG32.CD
open V
variable {n : Level}

def Active (S : V n → Prop) := ∃ i, S i ∧ i ≠ z

instance existsV {P : V n → Prop} [d : DecidablePred P] : Decidable (∃ i, P i) :=
  match @allV n (fun i => ¬P i) (fun i => @instDecidableNot _ (d i)) with
  | isTrue h => isFalse (fun ⟨i,p⟩ => h i p)
  | isFalse h => isTrue (by
      cases scan (fun i => ¬P i) with
      | inl a => exact False.elim (h a)
      | inr b =>
        obtain ⟨i,q⟩ := b
        cases d i with
        | isTrue t => exact ⟨i,t⟩
        | isFalse t => exact False.elim (q t))

local instance (priority := high) exFin : {m : Nat} → (P : Fin m → Prop) →
    [DecidablePred P] → Decidable (∃ i, P i)
  | 0, _, _ => isFalse (fun ⟨i,_⟩ => Nat.not_lt_zero _ i.isLt)
  | m+1, P, d =>
    match d ⟨0,Nat.zero_lt_succ _⟩ with
    | isTrue p => isTrue ⟨_,p⟩
    | isFalse p =>
      match @exFin m (fun i => P i.succ) (fun i => d i.succ) with
      | isTrue h => isTrue (by obtain ⟨i,e⟩ := h; exact ⟨i.succ,e⟩)
      | isFalse h => isFalse (by
        intro t
        obtain ⟨⟨k,e⟩,a⟩ := t
        cases k with
        | zero => exact p a
        | succ k => exact h ⟨⟨k,Nat.lt_of_succ_lt_succ e⟩,a⟩)

/-- Structural lookup for the small incidence tables. -/
def tableAt {α : Type} : List α → Nat → α → α
  | [], _, fallback => fallback
  | a :: _, 0, _ => a
  | _ :: rest, i+1, fallback => tableAt rest i fallback

/-- Seven singleton points, seven Fano lines, and the full octonion plane.
    Every mask here includes the scalar coordinate. -/
def baseCell (i : Fin 15) (x : V (stage 0)) : Prop :=
  let m := tableAt [3,5,9,17,33,65,129,15,51,195,85,165,153,105,255] i.val 0
  (m >>> index x) % 2 = 1

def pattern3 (a b c d e f g : Bool) (x : V (stage 0)) : Prop :=
  tableAt [true,a,b,c,d,e,f,g] (index x) false = true

set_option maxHeartbeats 4000000 in
theorem base_properties :
    (∀ i, Closed (baseCell i) ∧ Active (baseCell i)) ∧
    (∀ i j, (∀ x, baseCell i x ↔ baseCell j x) → i = j) := by
  unfold Closed Active baseCell
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem base_exhaustive : ∀ a b c d e f g : Bool,
    Closed (pattern3 a b c d e f g) → Active (pattern3 a b c d e f g) →
      ∃ i : Fin 15, ∀ x, pattern3 a b c d e f g x ↔ baseCell i x := by
  unfold Closed Active pattern3 baseCell
  decide +kernel

theorem include_zero {S : V n → Prop} (cl : Closed S) (a : Active S) : S z := by
  obtain ⟨i,p,_⟩ := a
  have h := cl i i p p
  rw [self_add] at h; exact h

theorem encode_base (S : V (stage 0) → Prop) [d : DecidablePred S]
    (cl : Closed S) (a : Active S) : ∃ i : Fin 15, ∀ x, S x ↔ baseCell i x := by
  let bit := fun x => decide (S x)
  let B := pattern3 (bit (lo (lo (hi pt)))) (bit (lo (hi (lo pt)))) (bit (lo (hi (hi pt))))
    (bit (hi (lo (lo pt)))) (bit (hi (lo (hi pt)))) (bit (hi (hi (lo pt)))) (bit (hi (hi (hi pt))))
  have e : ∀ x, S x ↔ B x := by
    intro x
    have t : ∀ j, S j ↔ bit j = true := fun j => ⟨fun p => decide_eq_true p, of_decide_eq_true⟩
    cases x with
    | lo i =>
      cases i with
      | lo j =>
        cases j with
        | lo k => cases k; exact ⟨fun _ => rfl,fun _ => include_zero cl a⟩
        | hi k => cases k; exact t (lo (lo (hi pt)))
      | hi j =>
        cases j with
        | lo k => cases k; exact t (lo (hi (lo pt)))
        | hi k => cases k; exact t (lo (hi (hi pt)))
    | hi i =>
      cases i with
      | lo j =>
        cases j with
        | lo k => cases k; exact t (hi (lo (lo pt)))
        | hi k => cases k; exact t (hi (lo (hi pt)))
      | hi j =>
        cases j with
        | lo k => cases k; exact t (hi (hi (lo pt)))
        | hi k => cases k; exact t (hi (hi (hi pt)))
  have bc : Closed B := fun x y p q => (e _).mp (cl _ _ ((e x).mpr p) ((e y).mpr q))
  obtain ⟨v,s,h⟩ := a
  have ba : Active B := ⟨v,(e v).mp s,h⟩
  obtain ⟨i,r⟩ := base_exhaustive _ _ _ _ _ _ _ bc ba
  exact ⟨i,fun x => (e x).trans (r x)⟩

end SedenionPG32.CD
