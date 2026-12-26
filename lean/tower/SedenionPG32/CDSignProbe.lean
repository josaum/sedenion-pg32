import SedenionPG32.WireResults

/- A signed defect test for every demand. For an incompatible pair, in
   one fixed column and XOR displacement, flipping one sign changes just
   that pair's vote. The paired assignments cannot both give zero. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive Passes

variable {k n m : Nat} {S : V (stage k) → Prop} [DecidablePred S]

variable {l : Level} {P : V l → Prop} [DecidablePred P] {i d t : V l}

def Trigger (P : V l → Prop) (d t i : V l) :=
  required P i ∧ required P (i ⊹ d) ∧ index i < index (i ⊹ d) ∧
    chain i (i ⊹ d) t = chain (i ⊹ d) i t

instance triggerDec (P : V l → Prop) [DecidablePred P] (d t i : V l) :
    Decidable (Trigger P d t i) := by unfold Trigger required; infer_instance

def toggle (i : V l) (f : V l → Bool) (x : V l) := if x=i then !(f x) else f x
def polarity (d t : V l) (f : V l → Bool) (i : V l) :=
  (f i ^^ f (i ⊹ d)) ^^ chain i (i ⊹ d) t

def BinAt (P : V l → Prop) (d t : V l) (f : V l → Bool) (b : Bool) (i : V l) :=
  Trigger P d t i ∧ polarity d t f i = b

instance binAtDec (P : V l → Prop) [DecidablePred P] (d t : V l) (f : V l → Bool) (b : Bool) :
    DecidablePred (BinAt P d t f b) := by intro i; unfold BinAt; infer_instance

def Balanced (P : V l → Prop) [DecidablePred P] (d t : V l) (f : V l → Bool) :=
  setSize (BinAt P d t f false) = setSize (BinAt P d t f true)

theorem locate (h : ¬Compatible P) : ∃ i d t, Trigger P d t i := by
  obtain ⟨a,b,k0,x,y,z1,z2,p,w⟩ := bad_column P h
  by_cases e : index a < index b
  · refine ⟨a,a ⊹ b,k0,?_⟩
    unfold Trigger
    rw [SedenionPG32.CD.cancel]
    exact ⟨⟨x,z1⟩,⟨y,z2⟩,e,w⟩
  have g : index b < index a := Nat.lt_of_le_of_ne (Nat.le_of_not_lt e)
    (fun q => p ((index_numbers _).inj a b q.symm))
  refine ⟨b,b ⊹ a,k0,?_⟩
  unfold Trigger
  rw [SedenionPG32.CD.cancel]
  exact ⟨⟨y,z2⟩,⟨x,z1⟩,g,w.symm⟩

theorem quiet (h : Compatible P) (d t : V l) (f : V l → Bool) : Balanced P d t f := by
  have empty (b : Bool) : setSize (BinAt P d t f b) = 0 := by
    unfold setSize
    apply Sparse.Action.sum_zero
    intro x
    apply ite_eq_right
    rintro ⟨⟨a,c,g,u⟩,_⟩
    have w := h _ _ a.1 c.1 a.2 c.2 (fun e => Nat.ne_of_lt g (congrArg index e)) t
    exact (by decide +kernel : ∀ i : Bool, i ≠ !i) _ (u.symm.trans w)
  exact (empty false).trans (empty true).symm

omit [DecidablePred P] in
theorem isolate (h : Trigger P d t i) (f : V l → Bool) :
    polarity d t (toggle i f) i = !(polarity d t f i) ∧
    ∀ x, Trigger P d t x → x ≠ i → polarity d t (toggle i f) x = polarity d t f x := by
  have ne : i ⊹ d ≠ i := fun e => Nat.ne_of_lt h.2.2.1 (congrArg index e.symm)
  constructor
  · unfold polarity toggle
    rw [ite_eq_left rfl,ite_eq_right ne]
    exact (by decide +kernel : ∀ a b c : Bool, ((!a ^^ b) ^^ c) = !((a ^^ b) ^^ c)) _ _ _
  intro x u q
  have v : x ⊹ d ≠ i := by
    intro e
    have w : i ⊹ d = x := by
      rw [← e,comm x d,comm (d ⊹ x) d,SedenionPG32.CD.cancel]
    have a := h.2.2.1
    have b := u.2.2.1
    rw [w] at a; rw [e] at b
    exact Nat.not_le_of_gt a (Nat.le_of_lt b)
  unfold polarity toggle
  rw [ite_eq_right q,ite_eq_right v]

theorem balancedSwap {f : V l → Bool} (h : Balanced P d t f) (b : Bool) :
    setSize (BinAt P d t f b) = setSize (BinAt P d t f (!b)) := by
  cases b
  · exact h
  exact Eq.symm h

theorem paired (h : Trigger P d t i) (f : V l → Bool) :
    Balanced P d t f → ¬Balanced P d t (toggle i f) := by
  intro u v
  let b := polarity d t f i
  obtain ⟨r,g⟩ := isolate h f
  have ne : (!b) ≠ b := by unfold b; cases polarity d t f i <;> decide
  have loss : setSize (BinAt P d t (toggle i f) b) < setSize (BinAt P d t f b) := by
    apply countStrict (x:=i) _ ⟨h,rfl⟩ (fun w => ne (r.symm.trans w.2))
    intro x w
    by_cases q : x=i
    · subst x; exact ⟨h,rfl⟩
    exact ⟨w.1,(g x w.1 q).symm.trans w.2⟩
  have gain : setSize (BinAt P d t f (!b)) ≤ setSize (BinAt P d t (toggle i f) (!b)) := by
    apply countSub
    intro x w
    by_cases q : x=i
    · subst x; exact ⟨h,r⟩
    exact ⟨w.1,(g x w.1 q).trans w.2⟩
  rw [balancedSwap u b,balancedSwap v b] at loss
  exact Nat.not_le_of_gt loss gain

theorem detectSign (h : ¬Compatible P) :
    ∃ i d t, P i ∧ ∀ f, Balanced P d t f → ¬Balanced P d t (toggle i f) := by
  obtain ⟨i,d,t,v⟩ := locate h
  exact ⟨i,d,t,v.1.1,paired v⟩

theorem starTest (P : V l → Prop) [DecidablePred P] (f : V l → Bool) :
    Compatible P ↔ (∀ d t, Balanced P d t f) ∧
      (∀ i, P i → ∀ d t, Balanced P d t (toggle i f)) := by
  refine ⟨fun h => ⟨fun d t => quiet h d t _,fun _ _ d t => quiet h d t _⟩,?_⟩
  intro w
  rcases edgeOr P with g|⟨i,j,a,b,p,v⟩
  · exact g
  obtain ⟨x,d,t,y,h⟩ := detectSign (P:=P) (fun r => v (r i j a.1 b.1 a.2 b.2 p))
  exact False.elim (h f (w.1 d t) (w.2 x y d t))

def Silent (P : V l → Prop) [DecidablePred P] (f : V l → Bool) :=
  (∀ d t, Balanced P d t f) ∧ (∀ i, P i → ∀ d t, Balanced P d t (toggle i f))

theorem silentIff (P : V l → Prop) [DecidablePred P] (f : V l → Bool) :
    Real.TwoSided P ↔ Silent P f :=
  (Real.two_sided P).trans (starTest P f)

end SedenionPG32.CD.Ratio
