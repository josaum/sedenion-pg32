import SedenionPG32.CDOptimal
namespace SedenionPG32.CD.Real
open V
variable {n m : Level}

def energy (x : Vector n) := dot x x
def subVec (x y : Vector n) (j : V n) := x j + -y j

theorem dot_congr {x y a b : Vector n} (p : ∀ i, x i ≈ᵣ a i) (q : ∀ i, y i ≈ᵣ b i) :
    dot x y ≈ᵣ dot a b := total_congr (fun i => (p i).mul (q i))

theorem energy_congr {x y : Vector n} (p : ∀ i, x i ≈ᵣ y i) :
    energy x ≈ᵣ energy y := dot_congr p p

theorem dist_congr {x y a b : Vector n} (p : ∀ i, x i ≈ᵣ a i) (q : ∀ i, y i ≈ᵣ b i) :
    distSq x y ≈ᵣ distSq a b := energy_congr (x:=subVec x y) (y:=subVec a b)
      (fun i => (p i).add (q i).neg)

theorem total_swap (f : V n → V m → Real) :
    total (fun i => total (f i)) ≈ᵣ total (fun j => total (fun i => f i j)) := by
  induction n with
  | base => exact reflexive _
  | next n ih =>
    have a := ih (fun i j => f (lo i) j)
    have b := ih (fun i j => f (hi i) j)
    exact (a.add b).trans (total_add _ _).symm

theorem total_mul (x : Vector n) (a : Real) :
    total (fun i => x i*a) ≈ᵣ total x*a := by
  induction n with
  | base => exact reflexive _
  | next n ih =>
    have p := (ih (fun j => x (lo j))).add (ih (fun j => x (hi j)))
    exact p.trans (((mulC _ _).add (mulC _ _)).trans
      ((dist _ _ _).symm.trans (mulC _ _)))

theorem energy_delta (a : V n) (r : Real) (x : Vector n) (h : x a ≈ᵣ 0) :
    energy (fun j => delta a r j + x j) ≈ᵣ r*r + energy x := by
  let f := fun i => delta a (r*r) i
  let g := fun i => x i * x i
  have p : ∀ i, (delta a r i+x i)*(delta a r i+x i) ≈ᵣ f i+g i := by
    intro i
    unfold f g delta
    by_cases d : i = a
    · subst i; rw [ite_eq_left rfl,ite_eq_left rfl]
      have v := ((reflexive r).add h).trans (addZ r)
      have w := (h.mul h).trans (mulZ _)
      exact (v.mul v).trans (((reflexive _).add w).trans (addZ _)).symm
    · rw [ite_eq_right d,ite_eq_right d]
      exact ((left_zero _).mul (left_zero _)).trans (left_zero _).symm
  have s : total f ≈ᵣ r*r := by
    have u := single f a (fun i d => by unfold f delta; rw [ite_eq_right d]; exact reflexive _)
    have w : f a = r*r := by unfold f delta; rw [ite_eq_left rfl]
    rw [w] at u; exact u
  exact (total_congr p).trans ((total_add f g).trans (s.add (reflexive _)))

theorem synth_energy {S : V n → Prop} {t : Coeffs n} (h : Shape S t) :
    energy (synth t) ≈ᵣ weight t := by
  induction t generalizing S with
  | nil => exact total_null (x:=fun _ : V n => (0:Real)*0) (fun _ => mulZ _)
  | cons a t ih =>
    obtain ⟨i,r⟩ := a
    obtain ⟨_,_,v⟩ := h
    have e := outside v i (fun _ _ q => q.2)
    exact (energy_delta i r _ e).trans ((reflexive _).add (ih v))

theorem realize_energy (r : Real) {t : Coeffs n} {S : V n → Prop} (h : Shape S t) :
    energy (realize r t) ≈ᵣ r*r + weight t :=
  (energy_delta z r (synth t) (outside h z (fun _ d _ => Ne.symm d))).trans
    ((reflexive _).add (synth_energy h))

theorem gram_slots {S : V n → Prop} (ok : Compatible S) (r : Real) {t : Coeffs n}
    (v : Shape S t) (x y : Vector n) :
    dot (product true r t x) (product true r t y) ≈ᵣ (r*r + weight t) * dot x y := by
  apply transfer; intro i
  obtain ⟨d,R,T,f,w,b⟩ := coordinates r t i
  obtain ⟨e,X,p,u⟩ := grid x i
  obtain ⟨l,Y,q,g⟩ := grid y i
  have a := (at_right w b u).dot (at_right w b g)
  have z0 := ((w.mul w).add b.weight).mul (u.dot g)
  rw [Sparse.gramRight S ok R T (b.shape S v),Q.mul4 d e d l] at a
  exact ⟨_,_,Nat.mul_pos (Nat.mul_pos f f) (Nat.mul_pos p q),a,z0⟩

theorem gram_dense {S : V n → Prop} [DecidablePred S] (ok : Compatible S)
    {q : Vector n} (onS : On S q) (x y : Vector n) :
    dot (dense true q x) (dense true q y) ≈ᵣ energy q * dot x y := by
  obtain ⟨t,v,h⟩ := expansion S q onS
  have lift : ∀ (x : Vector n) j, dense true q x j ≈ᵣ product true (q z) t x j :=
    fun x j => (dense_congr true (y:=x) (y':=x) (fun i => (h i).symm)
      (fun _ => reflexive _) j).trans (dense_product _ _ _ _ _)
  have e := (energy_congr h).symm.trans (realize_energy (q z) v)
  exact (dot_congr (lift x) (lift y)).trans
    ((gram_slots ok (q z) v x y).trans (e.symm.mul (reflexive _)))

theorem dense_neg (x y : Vector n) (i : V n) :
    dense false (fun j => -x j) y i ≈ᵣ -dense false x y i := by
  apply Same.trans _ (total_neg (fun j => x j * entry false j y i))
  apply total_congr; intro j
  exact (mulC _ _).trans ((mulN _ _).trans (mulC _ _).neg)

theorem dense_difference (q x y : Vector n) (i : V n) :
    subVec (dense true q x) (dense true q y) i ≈ᵣ dense true q (subVec x y) i := by
  have a := (switch q x i).add (switch q y i).neg
  have b := (reflexive (dense false x q i)).add (dense_neg y q i).symm
  exact a.trans (b.trans ((dense_add false x (fun j => -y j) q i).symm.trans
    (switch q (subVec x y) i).symm))

theorem scale_dense {S : V n → Prop} [DecidablePred S] (ok : Compatible S)
    {q : Vector n} (onS : On S q) (x y : Vector n) :
    distSq (dense true q x) (dense true q y) ≈ᵣ energy q * distSq x y :=
  (energy_congr (dense_difference q x y)).trans (gram_dense ok onS (subVec x y) (subVec x y))

end SedenionPG32.CD.Real
