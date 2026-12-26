import SedenionPG32.SparseOrbits
-- Recursive index families reduce across stages during elaboration.
set_option backward.isDefEq.respectTransparency false

namespace SedenionPG32.CD.Sparse.Action
open V
open GL (Fiber transport)
def seedWidth (a : Fin 9) := tableAt [7,21,7,28,28,7,21,7,1] a.val 0

def width : (k : Nat) → Label k → Nat
  | 0,r => seedWidth r
  | _+1,.inl _ => 1
  | k+1,.inr (.inl (.inl a)) | k+1,.inr (.inr (.inl a))
  | k+1,.inr (.inl (.inr (.inl a))) | k+1,.inr (.inr (.inr (.inl a))) => width k a
  | k+1,.inr (.inl (.inr (.inr u))) | k+1,.inr (.inr (.inr (.inr u))) => GL.width k u.val

set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

def predicate (r : Fin 9) (u : V (stage 4)) := u ≠ z ∧ (hint u).1 = r
instance predDec (r : Fin 9) : DecidablePred (predicate r) :=
  fun _ => by unfold predicate; infer_instance

theorem seed_counts : ∀ r, vSum (fun x => GL.bit (predicate r x)) = seedWidth r := by
  decide +kernel

theorem seed_count (r : Fin 9) : Size {a : Direction 4 // kind a = r} (seedWidth r) := by
  rw [← seed_counts]
  have h := dependent_count (fun x => GL.Mark (predicate r x))
    (fun x => GL.bit (predicate r x)) (fun _ => GL.bit_count _)
  apply h.via (fun u => ⟨u.val.val,(),u.val.property,u.property⟩)
  · intro a b e
    have p := congrArg Sigma.fst e
    exact Subtype.ext (Subtype.ext p)
  · rintro ⟨x,⟨⟨⟩,d,h⟩⟩
    exact ⟨⟨⟨x,d⟩,h⟩,rfl⟩

/-- Constructive witness extraction by recursion in a finite binary cube. -/
def choose : {n : Level} → (P : V n → Prop) → [DecidablePred P] →
    (∃ x, P x) → {x // P x}
  | .base,P,_,h => ⟨pt,by obtain ⟨x,e⟩ := h; cases x; exact e⟩
  | .next n,P,d,h =>
    letI : DecidablePred (fun i => P (lo i)) := fun i => d (lo i)
    letI : DecidablePred (fun i => P (hi i)) := fun i => d (hi i)
    if p : ∃ i, P (lo i) then
      let a := choose (n:=n) (fun i => P (lo i)) p
      ⟨lo a.val,a.property⟩
    else
      let b := choose (n:=n) (fun i => P (hi i)) (by
        obtain ⟨i,u⟩ := h; cases i with
        | lo i => exact False.elim (p ⟨i,u⟩)
        | hi i => exact ⟨i,u⟩)
      ⟨hi b.val,b.property⟩

theorem seed_fiber (r : Fin 9) : Fiber kind r (seedWidth r) := by
  obtain ⟨f,h⟩ := seed_count r
  let X := {a : Direction 4 // kind a = r}
  let makeX := fun (x : V (stage 4)) (p : predicate r x) =>
    (⟨⟨x,p.1⟩,p.2⟩ : X)
  let P := fun (i : Fin (seedWidth r)) x => ∃ p : predicate r x, f (makeX x p) = i.val
  have d : ∀ i, DecidablePred (P i) := by
    intro i x
    by_cases p : predicate r x
    · by_cases e : f (makeX x p) = i.val
      · exact isTrue ⟨p,e⟩
      · exact isFalse (fun ⟨_,t⟩ => e t)
    · exact isFalse (fun ⟨a,_⟩ => p a)
  have s : ∀ i, ∃ x, P i x := by
    intro i; obtain ⟨a,e⟩ := h.onto _ i.isLt
    exact ⟨a.val.val,⟨a.val.property,a.property⟩,e⟩
  let w := fun i => @choose _ (P i) (d i) (s i)
  have b : ∀ i, predicate r (w i).val := by
    intro i; obtain ⟨p,_⟩ := (w i).property; exact p
  let c := fun i => makeX (w i).val (b i)
  have e : ∀ i, f (c i) = i.val := by
    intro i; obtain ⟨_,p⟩ := (w i).property; exact p
  refine ⟨fun i => (c i).val,fun i => (c i).property,?_,?_⟩
  · intro i j p
    have a : c i = c j := Subtype.ext p
    exact Fin.ext ((e i).symm.trans ((congrArg f a).trans (e j)))
  · intro a p
    let x : X := ⟨a,p⟩
    let i : Fin (seedWidth r) := ⟨f x,h.lt _⟩
    have t : c i = x := h.inj _ _ (e i)
    exact ⟨i,congrArg Subtype.val t⟩

end SedenionPG32.CD.Sparse.Action
