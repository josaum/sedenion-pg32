import SedenionPG32.CDDensify
namespace SedenionPG32.CD.Real
open V
variable {n : Level}

def total : {n : Level} → Vector n → Real
  | .base,x => x pt
  | .next _,x => total (fun i => x (lo i)) + total (fun i => x (hi i))

theorem total_congr {x y : Vector n} (h : ∀ i, x i ≈ᵣ y i) : total x ≈ᵣ total y := by
  induction n with
  | base => exact h pt
  | next l ih =>
    exact (ih (x:=fun i => x (lo i)) (y:=fun i => y (lo i)) (fun i => h (lo i))).add
      (ih (x:=fun i => x (hi i)) (y:=fun i => y (hi i)) (fun i => h (hi i)))

theorem middle (a b c d : Real) : (a+b)+(c+d) ≈ᵣ (a+c)+(b+d) := by
  have u : b+(c+d) ≈ᵣ c+(b+d) :=
    (addA b c d).symm.trans (((addC b c).add (reflexive d)).trans (addA _ _ _))
  exact (addA _ _ _).trans (((reflexive a).add u).trans (addA _ _ _).symm)

theorem total_add (x y : Vector n) :
    total (fun i => x i + y i) ≈ᵣ total x + total y := by
  induction n with
  | base => exact reflexive _
  | next l ih =>
    exact ((ih (fun i => x (lo i)) (fun i => y (lo i))).add
      (ih (fun i => x (hi i)) (fun i => y (hi i)))).trans (middle _ _ _ _)

theorem total_null {x : Vector n} (h : Null x) : total x ≈ᵣ 0 := by
  induction n with
  | base => exact h pt
  | next l ih =>
    exact ((ih (x:=fun i => x (lo i)) (fun i => h (lo i))).add
      (ih (x:=fun i => x (hi i)) (fun i => h (hi i)))).trans (addZ _)

theorem single (x : Vector n) (a : V n) (h : ∀ i, i ≠ a → x i ≈ᵣ 0) : total x ≈ᵣ x a := by
  induction a with
  | pt => exact reflexive _
  | lo a ih =>
    have e := ih (fun i => x (lo i)) (fun i d => h _ (fun r => d (lo.inj r)))
    have g := total_null (x:=fun i => x (hi i)) (fun i => h _ (by intro w; cases w))
    exact (e.add g).trans (addZ _)
  | hi a ih =>
    have e := ih (fun i => x (hi i)) (fun i d => h _ (fun r => d (hi.inj r)))
    have g := total_null (x:=fun i => x (lo i)) (fun i => h _ (by intro w; cases w))
    exact (g.add e).trans (left_zero _)

/-- The signed Cayley–Dickson convolution over every binary index. -/
def dense (b : Bool) (x y : Vector n) (k : V n) :=
  total (fun i => x i * entry b i y k)

theorem dense_congr (b : Bool) {x x' y y' : Vector n} (h : ∀ i, x i ≈ᵣ x' i)
    (p : ∀ i, y i ≈ᵣ y' i) (k : V n) : dense b x y k ≈ᵣ dense b x' y' k :=
  total_congr (fun i => (h i).mul (sign_congr _ (p (i ⊹ k))))

theorem dense_add (b : Bool) (x u y : Vector n) (k : V n) :
    dense b (fun i => x i + u i) y k ≈ᵣ dense b x y k + dense b u y k := by
  have d : ∀ i, (x i + u i)*entry b i y k ≈ᵣ x i*entry b i y k + u i*entry b i y k :=
    fun i => (mulC _ _).trans ((dist _ _ _).trans ((mulC _ _).add (mulC _ _)))
  exact (total_congr d).trans (total_add _ _)

theorem dense_delta (b : Bool) (a : V n) (r : Real) (y : Vector n) (k : V n) :
    dense b (delta a r) y k ≈ᵣ r * entry b a y k := by
  have h : ∀ i, i ≠ a → delta a r i * entry b i y k ≈ᵣ 0 := by
    intro i d; rw [delta,ite_eq_right d]
    exact (mulC _ _).trans (mulZ _)
  have e := single _ a h
  have f : delta a r a = r := by rw [delta,ite_eq_left rfl]
  exact e.trans (by rw [f]; exact reflexive _)

theorem dense_synth (b : Bool) (t : Coeffs n) (y : Vector n) (k : V n) :
    dense b (synth t) y k ≈ᵣ mix b t y k := by
  induction t with
  | nil =>
    exact total_null (x:=fun i => (0:Real)*entry b i y k)
      (fun _ => (mulC _ _).trans (mulZ _))
  | cons a t ih =>
    obtain ⟨i,r⟩ := a
    exact (dense_add b (delta i r) (synth t) y k).trans ((dense_delta b i r y k).add ih)

theorem dense_product (b : Bool) (r : Real) (t : Coeffs n) (y : Vector n) (k : V n) :
    dense b (realize r t) y k ≈ᵣ product b r t y k := by
  have a := dense_delta b z r y k
  have u : entry b z y k = y k := by
    unfold entry; rw [z_add,unitL,unitR]; cases b <;> rfl
  rw [u] at a
  exact (dense_add b (delta z r) (synth t) y k).trans (a.add (dense_synth _ _ _ _))

def DenseFree (b : Bool) (S : V n → Prop) :=
  ∀ x : Vector n, On S x → ¬Null x → ∀ y : Vector n, Null (dense b x y) → Null y

theorem dense_iff (b : Bool) (S : V n → Prop) [DecidablePred S] : DenseFree b S ↔ Free b S := by
  constructor
  · intro h r t v p y e
    exact h (realize r t) (realize_on r v) (fun u => p ((null_iff r v).mp u)) y
      (fun k => (dense_product b r t y k).trans (e k))
  · intro h x u d y e
    obtain ⟨t,v,w⟩ := expansion S x u
    apply h (x z) t v
    · exact fun p => d (fun i => (w i).symm.trans ((null_iff _ v).mpr p i))
    · intro k
      exact (dense_product b (x z) t y k).symm.trans
        ((dense_congr b w (y:=y) (y':=y) (fun i => reflexive _) k).trans (e k))

theorem dense_cells (b : Bool) (k : Nat) (S : V (stage k) → Prop) [DecidablePred S]
    (cl : Closed S) : DenseFree b S ↔ ∃ c : Block k, ∀ i, S i → carrier k c i :=
  (dense_iff b S).trans (free_cells b k S cl)

end SedenionPG32.CD.Real
