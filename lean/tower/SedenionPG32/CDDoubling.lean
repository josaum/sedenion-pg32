import SedenionPG32.CDRealEcho
namespace SedenionPG32.CD.Real
open V
variable {n : Level}

theorem total_shift (k : V n) (f : Vector n) :
    total (fun j => f (k ⊹ j)) ≈ᵣ total f := by
  induction k with
  | pt => exact reflexive _
  | lo a ih =>
    exact (ih (fun i => f (lo i))).add (ih (fun i => f (hi i)))
  | hi a ih =>
    exact ((ih (fun i => f (hi i))).add (ih (fun i => f (lo i)))).trans (addC _ _)

theorem total_neg (f : Vector n) : total (fun i => -f i) ≈ᵣ -total f := by
  induction n with
  | base => exact reflexive _
  | next n ih =>
    exact ((ih (fun i => f (lo i))).add (ih (fun i => f (hi i)))).trans (negA _ _).symm

theorem exchange (b : Bool) (x y : Real) : x * sign b y ≈ᵣ y * sign b x := by
  cases b
  · exact mulC _ _
  · exact (mulN x y).trans ((mulC x y).neg.trans (mulN y x).symm)

theorem switch (x y : Vector n) (k : V n) : dense true x y k ≈ᵣ dense false y x k := by
  let f := fun i => y i * sign (s i (i ⊹ k)) (x (i ⊹ k))
  apply Same.trans _ (total_shift k f)
  apply total_congr
  intro i
  change x i * sign (s (i ⊹ k) i) (y (i ⊹ k)) ≈ᵣ
    y (k ⊹ i) * sign (s (k ⊹ i) (k ⊹ i ⊹ k)) (x (k ⊹ i ⊹ k))
  rw [comm (k ⊹ i) k,cancel,comm k i]
  exact exchange _ _ _

theorem sign_xor (a b : Bool) (x : Real) :
    sign (a ^^ b) x ≈ᵣ sign b (sign a x) := by
  cases a <;> cases b <;> first | exact reflexive _ | exact (negN x).symm

theorem sign_minus (a b : Bool) (x : Real) :
    sign ((!a) ^^ b) x ≈ᵣ -sign b (sign a x) := by
  cases a <;> cases b
  · exact reflexive _
  · exact (negN x).symm
  · exact (negN x).symm
  · exact (negN (-x)).symm

def low (x : Vector (.next n)) (i : V n) := x (lo i)
def high (x : Vector (.next n)) (i : V n) := x (hi i)

theorem lower_half (x y : Vector (.next n)) (k : V n) :
    dense false x y (lo k) ≈ᵣ dense false (low x) (low y) k +
      -dense false (star (high y)) (high x) k := by
  let f := fun i => high x i * entry true i (star (high y)) k
  have e : total (fun i => high x i *
      sign ((!bar (i ⊹ k)) ^^ s (i ⊹ k) i) (high y (i ⊹ k))) ≈ᵣ -total f := by
    apply Same.trans _ (total_neg f); apply total_congr
    intro i
    exact ((reflexive _).mul (sign_minus _ _ _)).trans (mulN _ _)
  exact (reflexive _).add (e.trans (switch (high x) (star (high y)) k).neg)

theorem upper_half (x y : Vector (.next n)) (k : V n) :
    dense false x y (hi k) ≈ᵣ dense false (high y) (low x) k +
      dense false (high x) (star (low y)) k := by
  have e : total (fun i => high x i *
      sign (bar (i ⊹ k) ^^ s i (i ⊹ k)) (low y (i ⊹ k))) ≈ᵣ
      dense false (high x) (star (low y)) k := by
    apply total_congr; intro i
    exact (reflexive _).mul (sign_xor _ _ _)
  exact (switch (low x) (high y) k).add e

/-- Literal pair recursion (a,b)(c,d) = (ac − d* b, da + b c*). -/
def cd : {n : Level} → Vector n → Vector n → Vector n
  | .base, x, y, pt => x pt * y pt
  | .next _, x, y, lo k =>
    cd (low x) (low y) k + -cd (star (high y)) (high x) k
  | .next _, x, y, hi k =>
    cd (high y) (low x) k + cd (high x) (star (low y)) k

theorem convolution (x y : Vector n) (k : V n) : dense false x y k ≈ᵣ cd x y k := by
  induction n with
  | base => cases k; exact reflexive _
  | next n ih =>
    cases k with
    | lo i => exact (lower_half x y i).trans ((ih _ _ _).add (ih _ _ _).neg)
    | hi i => exact (upper_half x y i).trans ((ih _ _ _).add (ih _ _ _))

theorem right_convolution (x y : Vector n) (k : V n) : dense true x y k ≈ᵣ cd y x k :=
  (switch x y k).trans (convolution y x k)

def TwoSided (S : V n → Prop) :=
  ∀ x : Vector n, On S x → ¬Null x → ∀ y : Vector n, (Null (cd x y) ∨ Null (cd y x)) → Null y

theorem dense_both (S : V n → Prop) :
    TwoSided S ↔ DenseFree false S ∧ DenseFree true S := by
  constructor
  · intro h
    exact ⟨fun x u p y q => h x u p y (.inl (fun i => (convolution x y i).symm.trans (q i))),
      fun x u p y q => h x u p y (.inr (fun i => (right_convolution x y i).symm.trans (q i)))⟩
  · rintro ⟨a,b⟩ x u p y (h|h)
    · exact a x u p y (fun i => (convolution x y i).trans (h i))
    · exact b x u p y (fun i => (right_convolution x y i).trans (h i))

/-- Testing finite inputs suffices in this direction, even without decidable membership. -/
theorem necessary (S : V n → Prop) (h : TwoSided S) : Compatible S := by
  apply (free_iff false S).mp
  intro r t v ne y e
  have a := ((dense_both S).mp h).1
  exact a (realize r t) (realize_on r v) (fun f => ne ((null_iff r v).mp f)) y
    (fun i => (dense_product false r t y i).trans (e i))

theorem sufficient (S : V n → Prop) [DecidablePred S] (h : Compatible S) : TwoSided S :=
  (dense_both S).mpr ⟨(dense_iff _ _).mpr ((free_iff _ _).mpr h),
    (dense_iff _ _).mpr ((free_iff _ _).mpr h)⟩

theorem echo_cd {m : Level} (h : Vector m) (bank : Bank n m) (r : Real) (t : Coeffs n) (i : V n) :
    pressure h bank r t i ≈ᵣ cd (feature h bank) (realize r t) i :=
  (pressure_product _ _ _ _ _).trans
    ((dense_product true r t _ i).symm.trans (right_convolution _ _ _))

end SedenionPG32.CD.Real
