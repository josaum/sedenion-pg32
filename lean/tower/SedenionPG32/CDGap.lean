import SedenionPG32.CDRowCount

/- The cover and packing optima are attained on the same demand, yet
   differ by one per embedded cycle at every level from dimension 32. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Adaptive
open V Passes
variable {r m : Nat}
attribute [local instance] SedenionPG32.CD.exFin

def alternating (i : Slot) := decide (i.val = 0 ∨ i.val = 2 ∨ i.val = 4)

theorem alternate : Apart alternating ∧ weight alternating = 3 := by
  unfold Apart; decide +kernel

theorem realized (r : Nat) : Packed (demand r) (3 * 2^r) := by
  let p := fun (_ : Tag r) => alternating
  have s := rows p
  have a : ∀ t, weight (p t) = 3 := fun _ => alternate.2
  rw [Sparse.Action.sum_eq a,uniform] at s
  obtain ⟨f,inj⟩ := enumerate s
  refine ⟨fun i => node r (f i).1 (f i).2.val,fun i => ⟨member _ _,nz _ _⟩,?_⟩
  intro i j ne
  refine ⟨fun e => ne (inj i j (rowInj (p:=p) (f:=node r)
    (fun t u a b _ _ => unique t u a b) _ _ e)),?_⟩
  intro h
  have d := (induced _ _ _ _).mp h
  exact alternate.1 _ _ (f i).2.property (f j).2.property d.2

theorem ceiling (h : Packed (demand r) m) : m ≤ 3 * 2^r := by
  obtain ⟨f,a,b⟩ := h
  let p (t : Tag r) (i : Slot) := decide (∃ j, f j = node r t i)
  have apart (t : Tag r) : Apart (p t) := by
    intro i j u v q
    obtain ⟨x,hx⟩ := of_decide_eq_true u
    obtain ⟨y,hy⟩ := of_decide_eq_true v
    have g := (induced t t i j).mpr ⟨rfl,q⟩
    rw [← hx,← hy] at g
    by_cases d : x = y
    · subst y; exact antiDiag _ g
    exact (b x y d).2 g
  have inside : ∀ j, ∃ w : Rows r p, node r w.1 w.2.val = f j := by
    intro j
    obtain ⟨t,i,e⟩ := (a j).1
    exact ⟨⟨t,i,decide_eq_true (show ∃ x, f x = node r t i from ⟨j,e.symm⟩)⟩,e⟩
  obtain ⟨g,e⟩ := selectFin (fun j (w : Rows r p) => node r w.1 w.2.val = f j) inside
  refine Nat.le_trans (compare (finSize m) (rows p) g ?_) ?_
  · intro i j w
    by_cases d : i = j
    · exact d
    exact False.elim ((b i j d).1 ((e i).symm.trans
      ((congrArg (fun w : Rows r p => node r w.1 w.2.val) w).trans (e j))))
  rw [← uniform]
  exact sumLe (fun t => (seven (p t) (apart t)).1)

theorem skip : ∀ i : Slot, i ≠ nextSlot (nextSlot i) ∧ ¬Near i (nextSlot (nextSlot i)) := by
  decide +kernel

/-- A colour shared by the endpoints of an edge suppresses its initial
    vertex. No two suppressed vertices are consecutive. Every remaining
    vertex has a distinct colour, even across different cycles. -/
def suppress (g : Slot → Nat) (i : Slot) := decide (g i = g (nextSlot i))

theorem four (g : Slot → Nat) (ok : ∀ i j, g i = g j → i ≠ j → Near i j) :
    4 ≤ weight (opposite (suppress g)) := by
  have bad (i : Slot) (a : suppress g i = true) (b : suppress g (nextSlot i) = true) : False :=
    (skip i).2 (ok _ _ ((of_decide_eq_true a).trans (of_decide_eq_true b)) (skip i).1)
  apply (seven _ _).2
  intro i j a b e
  rcases e with e|e
  · subst j; exact bad i a b
  subst i; exact bad j b a

theorem distinct {g : Slot → Nat} {i j : Slot} (a : opposite (suppress g) i = true)
    (b : opposite (suppress g) j = true) (h : g i = g j) : ¬ Near i j := by
  have no (x : Slot) (p : opposite (suppress g) x = true) (q : g x = g (nextSlot x)) : False := by
    have e : suppress g x = true := decide_eq_true q
    unfold opposite at p; rw [e] at p; cases p
  intro e
  rcases e with e|e
  · subst j; exact no i a h
  subst i; exact no j b h.symm

theorem lower (h : Covered (demand r) m) : 4 * 2^r ≤ m := by
  obtain ⟨X,s,C,a,b⟩ := h
  obtain ⟨f,q⟩ := select_finite
    (fun (t : Tag r) (g : Slot → X) => ∀ i, C (g i) (node r t i))
    (fun t => selectFin (fun i x => C x (node r t i)) (fun i => b _ (member _ _) (nz _ _)))
  obtain ⟨u,w⟩ := s
  let g := fun t i => u (f t i)
  have shared (t v : Tag r) (i j : Slot) (e : g t i = g v j) :
      t = v ∧ (i = j ∨ Near i j) := by
    by_cases d : node r t i = node r v j
    · have h := unique t v i j d
      exact ⟨h.1,.inl h.2⟩
    have same := w.inj (f t i) (f v j) e
    have ok := Real.necessary _ (a (f t i))
    have h := (induced t v i j).mp (ok _ _ (q t i) (by rw [same]; exact q v j)
      (nz t i) (nz v j) d)
    exact ⟨h.1,.inr h.2⟩
  let p := fun t => opposite (suppress (g t))
  have min (t : Tag r) : 4 ≤ weight (p t) :=
    four _ (fun i j e d => (shared t t i j e).2.resolve_left d)
  rw [← uniform]
  refine Nat.le_trans (sumLe (f:=fun _ => 4) (g:=fun t => weight (p t)) min)
    (compare (rows p) ⟨u,w⟩ (fun x => f x.1 x.2.val) ?_)
  apply rowInj (p:=p) (f:=f)
  intro t v i j l m e
  have h : g t i = g v j := congrArg u e
  obtain ⟨d,z0⟩ := shared t v i j h
  subst v
  exact ⟨rfl,z0.resolve_right (distinct l m h)⟩

theorem gap (r : Nat) : Minimum (demand r) (4 * 2^r) ∧ Maximum (demand r) (3 * 2^r) := by
  have e : 2^(2+r) = 4 * 2^r := by
    induction r with
    | zero => exact (Nat.mul_one _).symm
    | succ r ih => rw [Nat.add_succ,dbl,ih,dbl,Nat.mul_add]
  exact ⟨⟨e ▸ bands (2+r) (demand r),fun _ => lower⟩,realized r,fun _ => ceiling⟩

theorem fails (r : Nat) : ¬Tight (2+r) := by
  intro h
  obtain ⟨m,a,b⟩ := h (demand r)
  have lt : 3 * 2^r < 4 * 2^r := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
  exact Nat.not_le_of_gt lt (Nat.le_trans (lower a) (ceiling b))

theorem cutoff (k : Nat) : Tight k ↔ k ≤ 1 := by
  refine ⟨?_,small k⟩
  intro h
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    cases k with
    | zero => exact Nat.le_refl _
    | succ k =>
      have e : 2+k = k+2 := Nat.add_comm _ _
      exact False.elim (fails k (e.symm ▸ h))

end SedenionPG32.CD.Adaptive
