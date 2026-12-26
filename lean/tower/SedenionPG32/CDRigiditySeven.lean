import SedenionPG32.CDOutside

/- Recognize equality from the entire induced graph, without having to
   compute either optimum or certify maximality of the chosen family. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive Passes

variable {k n m : Nat} {S : V (stage k) → Prop} [DecidablePred S]

attribute [local instance] SedenionPG32.CD.exFin
variable {l : Level} {P : V l → Prop} {r : Nat}

theorem tripleCode (p : Slot → Bool) (h : Apart p) :
    ∃ f : Slot → Fin 3, ∀ i j, p i = true → p j = true → f i = f j → i=j := by
  obtain ⟨g,w⟩ := rowSize p
  let f (i : Slot) : Fin 3 := if u : p i = true then
    ⟨g ⟨i,u⟩,Nat.lt_of_lt_of_le (w.lt _) (Adaptive.seven p h).1⟩ else fz
  refine ⟨f,?_⟩
  intro i j a b e
  unfold f at e
  rw [dite_eq_left a,dite_eq_left b] at e
  exact congrArg Subtype.val (w.inj ⟨i,a⟩ ⟨j,b⟩ (congrArg Fin.val e))

theorem spanningBound (w : Spanning P r) (q : Packed P m) : m ≤ 3*r := by
  obtain ⟨v,a,b,e,u⟩ := w
  obtain ⟨f,g,h⟩ := q
  let p (t : Fin r) (i : Slot) := decide (∃ j, f j = v t i)
  have apart (t : Fin r) : Apart (p t) := by
    intro i j d l0 z0
    obtain ⟨x,hx⟩ := of_decide_eq_true d
    obtain ⟨y,hy⟩ := of_decide_eq_true l0
    have w0 := (e t t i j).mpr ⟨rfl,z0⟩
    rw [← hx,← hy] at w0
    by_cases k0 : x = y
    · subst y; exact antiDiag _ w0
    exact (h x y k0).2 w0
  obtain ⟨code,inj⟩ := selectFin
    (fun t : Fin r => fun c : Slot → Fin 3 =>
      ∀ i j, p t i = true → p t j = true → c i = c j → i=j)
    (fun t => tripleCode _ (apart t))
  have hit (j) : ∃ x : Fin r × Slot, v x.1 x.2 = f j := by
    obtain ⟨s,i,z0⟩ := u _ (g j).1
    exact ⟨(s,i),z0⟩
  obtain ⟨y,t⟩ := selectFin (fun j (x : Fin r × Slot) => v x.1 x.2 = f j) hit
  have active (j) : p (y j).1 (y j).2 = true :=
    decide_eq_true (show ∃ i, f i = v (y j).1 (y j).2 from ⟨j,(t j).symm⟩)
  apply Adaptive.compare (finSize m) (gridSize r 3) (fun j => ((y j).1,code (y j).1 (y j).2))
  intro i j eq
  have l0 : (y i).1 = (y j).1 := congrArg (fun z0 : Fin r × Fin 3 => z0.1) eq
  have r0 : code (y i).1 (y i).2 = code (y j).1 (y j).2 := congrArg Prod.snd eq
  have left0 := active i
  rw [l0] at left0 r0
  have s := inj (y j).1 _ _ left0 (active j) r0
  have edge : f i = f j := by rw [← t i,← t j,l0,s]
  exact Decidable.byContradiction (fun ne => (h i j ne).1 edge)

theorem spanningIff (h : TwoRows k S) (t : Minimum S n) (a : Maximum S m) :
    3*n = 4*m ↔ ∃ r, Spanning S r := by
  constructor
  · intro e
    obtain ⟨r,d,q⟩ := (exactCases h t a).mp e
    subst m
    exact ⟨r,fill (twoRowsPlain h) (twoRowsFive h) q a.2⟩
  rintro ⟨r,w⟩
  have q : Copies S r := by
    obtain ⟨f,v,i,j,_⟩ := w
    exact ⟨f,v,i,j⟩
  apply Nat.le_antisymm (twoRowsRatio h t a)
  have u := Nat.mul_le_mul_left 3 (copiesLower (twoRowsPlain h) q t.1)
  have v := Nat.mul_le_mul_left 4 (spanningBound w a.1)
  rw [← Z.nat_mul_assoc] at u v
  exact Nat.le_trans v u

end SedenionPG32.CD.Ratio
