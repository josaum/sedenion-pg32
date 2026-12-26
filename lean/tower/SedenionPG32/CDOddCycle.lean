import SedenionPG32.CDCartesian

/- An induced cycle in 32 dimensions, lifted to disjoint copies by using
   disjoint sets of low coordinates on the two parity classes. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Adaptive
open V Passes
variable {r : Nat}

abbrev Slot := Fin 7
def nextSlot (i : Slot) : Slot :=
  if h : i.val+1 < 7 then ⟨i.val+1,h⟩ else fz

def Near (i j : Slot) := nextSlot i = j ∨ nextSlot j = i
instance nearDec (i j : Slot) : Decidable (Near i j) := by unfold Near; infer_instance

def seed (b : Bool) (i : Slot) : V (stage 2) :=
  let a := if b then 4 else 1
  let x := GL.vec a
  let y := GL.vec (a+1)
  let w := GL.vec (a+2)
  tableAt [lo (lo x),lo (lo y),lo (hi y),hi (hi y),hi (hi w),hi (lo w),hi (lo x)] i.val z

set_option maxHeartbeats 4000000 in
theorem seedFacts :
    (∀ b i, seed b i ≠ z) ∧
    (∀ b c i j, seed b i = seed c j → b = c ∧ i = j) ∧
    (∀ b i j, Anti (seed b i) (seed b j) ↔ Near i j) := by
  unfold Anti
  decide +kernel

def node (r : Nat) (t : Tag r) (i : Slot) : V (stage (2+r)) :=
  attach 2 r t (seed (parity t) i)

def demand (r : Nat) (x : V (stage (2+r))) := ∃ t i, node r t i = x

theorem member (t : Tag r) (i : Slot) : demand r (node r t i) := ⟨t,i,rfl⟩

theorem nz (t : Tag r) (i : Slot) : node r t i ≠ z :=
  attachNZ t (seedFacts.1 _ _)

theorem unique (t u : Tag r) (i j : Slot) (e : node r t i = node r u j) :
    t = u ∧ i = j := by
  obtain ⟨h,g⟩ := (attachEq t u _ _).mp e
  exact ⟨h,(seedFacts.2.1 _ _ _ _ g).2⟩

theorem induced (t u : Tag r) (i j : Slot) :
    Anti (node r t i) (node r u j) ↔ t = u ∧ Near i j := by
  have h := cartesian t u (seedFacts.1 (parity t) i) (seedFacts.1 (parity u) j)
  constructor
  · intro p
    rcases h.mp p with ⟨e,q⟩|⟨e,q⟩
    · subst u; exact ⟨rfl,(seedFacts.2.2 _ _ _).mp q⟩
    exact False.elim (flips e (seedFacts.2.1 _ _ _ _ q).1)
  rintro ⟨e,q⟩
  subst u
  exact (cartesian t t (seedFacts.1 _ _) (seedFacts.1 _ _)).mpr
    (.inl ⟨rfl,(seedFacts.2.2 _ _ _).mpr q⟩)

theorem graph (t u : Tag r) (i j : Slot) :
    RightGraph.Edge (node r t i) (node r u j) ↔ t = u ∧ Near i j :=
  (edgeAnti (nz t i) (nz u j)).trans (induced t u i j)

attribute [local instance] SedenionPG32.CD.exFin

instance demandDec (r : Nat) : DecidablePred (demand r) := by
  intro x
  unfold demand
  infer_instance

end SedenionPG32.CD.Adaptive
