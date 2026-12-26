import SedenionPG32.CDSharpRows

/- Every point outside an induced union of heptagons extends a maximum
   packing of that union. Avoid its neighbors in every copy at once. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive Passes

variable {k n m : Nat} {S : V (stage k) → Prop} [DecidablePred S]

attribute [local instance] SedenionPG32.CD.exFin
variable {l : Level} {P : V l → Prop} {r : Nat}

def bypass (i : Slot) (j : Fin 3) : Slot :=
  let a := nextSlot i
  let b := nextSlot (nextSlot a)
  let c := nextSlot (nextSlot (nextSlot b))
  tableAt [a,b,c] j.val a

theorem bypassFacts :
    (∀ (i : Slot) (j k : Fin 3), j ≠ k →
      bypass i j ≠ bypass i k ∧ ¬Near (bypass i j) (bypass i k)) ∧
    (∀ (i : Slot) (j : Fin 3), ∃ u v, Near i u ∧ Near u v ∧ Near v (bypass i j)) :=
  by decide +kernel

theorem bypassAt (p : NoFive P) {x} (a : P x) (f : Slot → V l)
    (t : ∀ i, P (f i)) (d : ∀ i j, Near i j → Anti (f i) (f j)) :
    ∃ i : Slot, ∀ j, ¬Anti x (f (bypass i j)) := by
  have inst : Decidable (∃ i, Anti x (f i)) := by unfold Anti; infer_instance
  by_cases h : ∃ i, Anti x (f i)
  · obtain ⟨i,b⟩ := h
    refine ⟨i,?_⟩
    intro j g
    obtain ⟨u,v,r0,s,w⟩ := bypassFacts.2 i j
    exact p _ _ _ _ _ a (t i) (t u) (t v) (t _) b (d _ _ r0) (d _ _ s) (d _ _ w) g.symm
  exact ⟨fz,fun j b => h ⟨_,b⟩⟩

def Spanning (P : V l → Prop) (r : Nat) :=
  ∃ f : Fin r → Slot → V l, (∀ t i, P (f t i)) ∧
    (∀ t u i j, f t i = f u j → t=u ∧ i=j) ∧
    (∀ t u i j, Anti (f t i) (f u j) ↔ t=u ∧ Near i j) ∧
    ∀ x, P x → ∃ t i, f t i = x

theorem fill (p : Plain P) (b : NoFive P) (w : Copies P r) (a : AtMost P (3*r)) :
    Spanning P r := by
  obtain ⟨f,v,t,e⟩ := w
  refine ⟨f,v,t,e,?_⟩
  intro x u
  apply Decidable.byContradiction
  intro miss
  obtain ⟨g,h⟩ := selectFin (fun s i => ∀ j, ¬Anti x (f s (bypass i j)))
    (fun s => bypassAt b u (f s) (v s) (fun i j q => (e s s i j).mpr ⟨rfl,q⟩))
  obtain ⟨l0,y⟩ := enumerate (gridSize r 3)
  let node0 := fun z0 : Fin r × Fin 3 => f z0.1 (bypass (g z0.1) z0.2)
  have independent (i j : Fin r × Fin 3) (ne : i ≠ j) :
      node0 i ≠ node0 j ∧ ¬Anti (node0 i) (node0 j) := by
    obtain ⟨i,s⟩ := i
    obtain ⟨j,z0⟩ := j
    constructor
    · intro eq
      obtain ⟨r0,q⟩ := t i j _ _ eq
      subst j
      exact (bypassFacts.1 (g i) s z0 (fun l0 => ne (congrArg (Prod.mk i) l0))).1 q
    intro edge
    obtain ⟨r0,q⟩ := (e i j _ _).mp edge
    subst j
    exact (bypassFacts.1 (g i) s z0 (fun l0 => ne (congrArg (Prod.mk i) l0))).2 q
  have k0 : Packed (keep P x) (3*r) := by
    refine ⟨fun i => node0 (l0 i),?_,fun i j n0 =>
      independent _ _ (fun e0 => n0 (y i j e0))⟩
    intro i
    exact ⟨⟨v _ _,fun q => miss ⟨_,_,q.symm⟩,h _ _⟩,p _ (v _ _)⟩
  exact Nat.not_succ_le_self _ (a _ ((more P _).mpr ⟨x,u,p _ u,k0⟩))

end SedenionPG32.CD.Ratio
