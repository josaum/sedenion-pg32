import SedenionPG32.CDPentagon

/- A homomorphic image of a heptagon in a graph of odd girth at least
   seven is automatically induced. Four-step detours exclude extra edges. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive Passes

variable {k n m : Nat} {S : V (stage k) → Prop} [DecidablePred S]

variable {l : Level} {P Q : V l → Prop}
attribute [local instance] SedenionPG32.CD.exFin

def SevenCycle (P : V l → Prop) :=
  ∃ f : Slot → V l, (∀ i, P (f i)) ∧ (∀ i j, f i = f j → i = j) ∧
    (∀ i j, Anti (f i) (f j) ↔ Near i j)

theorem liftSeven (e : ∀ i, Q i → P i) (g : SevenCycle Q) : SevenCycle P := by
  obtain ⟨f,h,t,w⟩ := g
  exact ⟨f,fun i => e _ (h i),t,w⟩

def WalkSeven (P : V l → Prop) :=
  ∃ a b c d e f g, P a ∧ P b ∧ P c ∧ P d ∧ P e ∧ P f ∧ P g ∧
    Anti a b ∧ Anti b c ∧ Anti c d ∧ Anti d e ∧ Anti e f ∧ Anti f g ∧ Anti g a

set_option synthInstance.maxSize 1024 in
instance walkSevenDec (P : V l → Prop) [DecidablePred P] : Decidable (WalkSeven P) := by
  unfold WalkSeven Anti
  infer_instance

theorem detour : ∀ i j : Slot, Near i j ∨
    ∃ r s t, Near i r ∧ Near r s ∧ Near s t ∧ Near t j := by decide +kernel

theorem twinFree : ∀ i j : Slot, (∀ t, Near i t ↔ Near j t) → i = j := by decide +kernel

theorem inducedSeven (p : NoFive P) (f : Slot → V l) (u : ∀ i, P (f i))
    (v : ∀ i, Anti (f i) (f (nextSlot i))) : SevenCycle P := by
  have along (i j : Slot) (e : Near i j) : Anti (f i) (f j) := by
    rcases e with rfl | rfl
    · exact v _
    exact (v _).symm
  have eqv (i j : Slot) : Anti (f i) (f j) ↔ Near i j := by
    refine ⟨?_,along i j⟩
    intro a
    rcases detour i j with e|⟨r,s,t,x,y,w,z0⟩
    · exact e
    exact False.elim (p _ _ _ _ _ (u i) (u r) (u s) (u t) (u j)
      (along _ _ x) (along _ _ y) (along _ _ w) (along _ _ z0) a.symm)
  refine ⟨f,u,?_,eqv⟩
  intro i j e
  apply twinFree
  intro t
  exact (eqv i t).symm.trans (by rw [e]; exact eqv _ _)

theorem slotList : ∀ i : Slot, i=⟨0,by decide⟩ ∨ i=⟨1,by decide⟩ ∨ i=⟨2,by decide⟩ ∨ i=⟨3,by decide⟩ ∨ i=⟨4,by decide⟩ ∨ i=⟨5,by decide⟩ ∨ i=⟨6,by decide⟩ := by decide +kernel

theorem walkInduced (p : NoFive P) (q : WalkSeven P) : SevenCycle P := by
  obtain ⟨a,b,c,d,e,f,g,ha,hb,hc,hd,he,hf,hg,x,y,t,o,r,s,v⟩ := q
  let nodeAt (i : Slot) := tableAt [a,b,c,d,e,f,g] i.val z
  apply inducedSeven p nodeAt
  · intro i
    rcases slotList i with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact he
    · exact hf
    exact hg
  intro i
  rcases slotList i with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact x
  · exact y
  · exact t
  · exact o
  · exact r
  · exact s
  exact v

end SedenionPG32.CD.Ratio
