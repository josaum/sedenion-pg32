import SedenionPG32.RatioResults

/- Vertex deletion costs for triangle-free compatibility graphs.
   Scalar-free predicates make the graph order unambiguous. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive
variable {k m n : Nat} {l : Level} {P Q : V l → Prop}

def Plain (P : V l → Prop) := ∀ i, P i → i ≠ z
def TriangleFree (P : V l → Prop) :=
  ∀ i j t, P i → P j → P t → Anti i j → Anti i t → Anti j t → False

theorem Plain.sub (u : Plain P) (h : ∀ i, Q i → P i) : Plain Q := fun i e => u i (h i e)
theorem TriangleFree.sub (u : TriangleFree P) (h : ∀ i, Q i → P i) : TriangleFree Q :=
  fun i j t a b c => u i j t (h i a) (h j b) (h t c)

theorem uniteCover {R : V l → Prop} (a : Covered P m) (b : Covered Q n)
    (h : ∀ i, R i → P i ∨ Q i) : Covered R (m+n) := by
  obtain ⟨X,d,f,u,w⟩ := a
  obtain ⟨Y,e,g,v,t⟩ := b
  refine ⟨X ⊕ Y,d.sum e,Sum.elim f g,?_,?_⟩
  · intro i; cases i with
    | inl x => exact u x
    | inr y => exact v y
  intro i hi nz
  rcases h i hi with p|q
  · obtain ⟨x,r⟩ := w i p nz; exact ⟨.inl x,r⟩
  obtain ⟨y,r⟩ := t i q nz; exact ⟨.inr y,r⟩

theorem oneClass [DecidablePred P] (h : Compatible P) : Covered P 1 :=
  ⟨Fin 1,finSize _,fun _ => P,fun _ => Real.sufficient _ h,fun _ e _ => ⟨fz,e⟩⟩

theorem pairClass {x y : V l} (d : Anti x y) : Covered (fun i => i = x ∨ i = y) 1 := by
  apply oneClass
  intro i j a b _ _ v
  rcases a with rfl | rfl <;> rcases b with rfl | rfl
  · exact False.elim (v rfl)
  · exact d
  · exact d.symm
  exact False.elim (v rfl)

def cost (S : V (stage k) → Prop) [DecidablePred S] := (plan k S).1

variable {S T : V (stage k) → Prop} [DecidablePred S] [DecidablePred T]
  {x y : V (stage k)}

theorem leastCost (S : V (stage k) → Prop) [DecidablePred S] : Minimum S (cost S) :=
  (planSpec k S).2

theorem costMono (d : ∀ i, T i → S i) : cost T ≤ cost S :=
  (leastCost T).2 _ (pullCover d (leastCost S).1)

theorem addAxis (x : V (stage k)) (d : ∀ i, S i → i ≠ x → T i) : cost S ≤ cost T + 1 := by
  have h : Covered (alone x) 1 := oneClass (by
    intro _ _ a b _ _ e; exact False.elim (e (Eq.trans a (Eq.symm b))))
  refine (leastCost S).2 _ (uniteCover (leastCost T).1 h ?_)
  intro i a; by_cases e : i = x
  · exact .inr e
  exact .inl (d i a e)

theorem addPair (p : Anti x y) (d : ∀ i, S i → i ≠ x → i ≠ y → T i) :
    cost S ≤ cost T + 1 := by
  refine (leastCost S).2 _ (uniteCover (leastCost T).1 (pairClass p) ?_)
  intro i a; by_cases e : i = x ∨ i = y
  · exact .inr e
  exact .inl (d i a (fun h => e (.inl h)) (fun h => e (.inr h)))

theorem omitLabel (h : Legal (required S) (n+1) (plan k S).2)
    (x : V (stage k)) (e : required S x)
    (sub : ∀ i, T i → S i) (u : ∀ i, T i → (plan k S).2 i ≠ (plan k S).2 x) :
    cost T ≤ n := by
  let f := (plan k S).2
  let g := fun i => exchange (f x) n (f i)
  refine (leastCost T).2 n (legalCover (f:=g) ?_)
  intro i a
  have ai := h i ⟨sub i a.1,a.2⟩
  refine ⟨?_,?_⟩
  · unfold g exchange
    rw [ite_eq_right (show f i ≠ f x from u i a.1)]
    by_cases w : f i = n
    · rw [ite_eq_left w]
      have b : f x ≠ n := fun r => u i a.1 (w.trans r.symm)
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (h x e).1) b
    rw [ite_eq_right w]
    exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ai.1) w
  intro j b v
  have p := congrArg (exchange (f x) n) v
  unfold g at p; rw [Adaptive.twice,Adaptive.twice] at p
  exact ai.2 j ⟨sub j b.1,b.2⟩ p

def Single (S : V (stage k) → Prop) [DecidablePred S] (x : V (stage k)) :=
  cost (minus S x) + 1 ≤ cost S

def Double (S : V (stage k) → Prop) [DecidablePred S] (x y : V (stage k)) :=
  cost (minus (minus S x) y) + 2 ≤ cost S

instance singleDec (S : V (stage k) → Prop) [DecidablePred S] (x : V (stage k)) :
    Decidable (Single S x) := by unfold Single; infer_instance
instance doubleDec (S : V (stage k) → Prop) [DecidablePred S] (x y : V (stage k)) :
    Decidable (Double S x y) := by unfold Double; infer_instance

theorem Single.mem (h : Single S x) : S x := by
  by_cases e : S x
  · exact e
  have d : cost S ≤ cost (minus S x) :=
    costMono (fun i v => ⟨v,fun p => e ((show i = x from p) ▸ v)⟩)
  exact False.elim (Nat.not_le_of_gt h d)

theorem Double.flip (h : Double S x y) : Double S y x :=
  Nat.le_trans (Nat.add_le_add_right
    (costMono (fun _ a => ⟨⟨a.1.1,a.2⟩,a.1.2⟩)) 2) h

theorem Double.exposed (h : Double S x y) : Single S x :=
  Nat.le_trans (Nat.add_le_add_right (addAxis y (fun _ a b => ⟨a,b⟩)) 1) h

theorem Double.far (h : Double S x y) (p : Anti x y) : False :=
  Nat.not_le_of_gt h (addPair p (fun _ v a b => ⟨⟨v,a⟩,b⟩))

theorem Double.distinct (h : Double S x y) : x ≠ y := by
  intro g; subst y
  exact Nat.not_le_of_gt h (addAxis x (fun _ v a => ⟨⟨v,a⟩,a⟩))

theorem peel (p : Plain S) (b : TriangleFree S) (a : S x) :
    Single S x ∨ ∃ y, S y ∧ Anti x y ∧ cost (minus (minus S x) y) + 1 ≤ cost S := by
  have t := (planSpec k S).1
  have l : required S x := ⟨a,p _ a⟩
  have pos : 0 < cost S := Nat.lt_of_le_of_lt (Nat.zero_le _) (t x l).1
  obtain ⟨n,v⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  have g : Legal (required S) (n+1) (plan k S).2 := by
    change Legal (required S) n.succ _
    rw [← v]; exact t
  let f := (plan k S).2
  by_cases h : ∃ y, S y ∧ y ≠ x ∧ f y = f x
  · obtain ⟨y,e,d,r⟩ := h
    have edge := (t x l).2 y ⟨e,p _ e⟩ r.symm (Ne.symm d)
    refine .inr ⟨y,e,edge,?_⟩
    rw [v]
    refine Nat.succ_le_succ (omitLabel g x l (fun _ u => u.1.1) ?_)
    intro i u q
    have w : required S i := ⟨u.1.1,p _ u.1.1⟩
    exact b x y i a e w.1 edge ((t x l).2 i w q.symm (Ne.symm u.1.2))
      ((t y ⟨e,p _ e⟩).2 i w (r.trans q.symm) (Ne.symm u.2))
  left; unfold Single; rw [v]
  exact Nat.succ_le_succ (omitLabel g x l (fun _ u => u.1)
    (fun i u q => h ⟨i,u.1,u.2,q⟩))

end SedenionPG32.CD.Ratio
