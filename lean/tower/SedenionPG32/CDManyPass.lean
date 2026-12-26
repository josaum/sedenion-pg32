import SedenionPG32.CDDenseGram
namespace SedenionPG32.CD.Passes
open V Real
variable {n l m : Level}

/-- A coordinate is transmitted exactly once. Compatibility is only
    required for the joint distance law, not for recombination. -/
def piece (f : V n → V l) (q : Vector n) (a : V l) (i : V n) :=
  if f i = a then q i else 0

def Safe (f : V n → V l) := ∀ a, Compatible (fun i => f i = a)

theorem on_piece (f : V n → V l) (q : Vector n) (a : V l) :
    On (fun i => f i = a) (piece f q a) := by
  intro i _ d; rw [piece,ite_eq_right d]; exact reflexive _

theorem split_energy (f : V n → V l) (q : Vector n) :
    total (fun a => energy (piece f q a)) ≈ᵣ energy q := by
  let b := fun a i => piece f q a i * piece f q a i
  apply Same.trans (total_swap b)
  apply total_congr; intro i
  have p : ∀ a, a ≠ f i → b a i ≈ᵣ 0 := by
    intro a d; unfold b piece; rw [ite_eq_right (Ne.symm d)]; exact mulZ _
  have e := single (fun a => b a i) (f i) p
  have t : b (f i) i = q i * q i := by unfold b piece; rw [ite_eq_left rfl]
  rw [t] at e; exact e

theorem sum_product (f : V n → V l) (q x : Vector n) (j : V n) :
    total (fun a => dense true (piece f q a) x j) ≈ᵣ dense true q x j := by
  let b := fun a i => piece f q a i * entry true i x j
  apply Same.trans (total_swap b)
  apply total_congr; intro i
  have p : ∀ a, a ≠ f i → b a i ≈ᵣ 0 := by
    intro a d; unfold b piece; rw [ite_eq_right (Ne.symm d)]
    exact (mulC _ _).trans (mulZ _)
  have e := single (fun a => b a i) (f i) p
  have t : b (f i) i = q i * entry true i x j := by unfold b piece; rw [ite_eq_left rfl]
  rw [t] at e; exact e

theorem sum_cd (f : V n → V l) (q x : Vector n) (j : V n) :
    total (fun a => cd x (piece f q a) j) ≈ᵣ cd x q j :=
  (total_congr (fun a => (right_convolution (piece f q a) x j).symm)).trans
    ((sum_product f q x j).trans (right_convolution q x j))

theorem joint_gram {f : V n → V l} (ok : Safe f) (q x y : Vector n) :
    total (fun a => dot (dense true (piece f q a) x) (dense true (piece f q a) y)) ≈ᵣ
      energy q * dot x y := by
  have h := fun a => gram_dense (ok a) (on_piece f q a) x y
  exact (total_congr h).trans ((total_mul _ _).trans ((split_energy f q).mul (reflexive _)))

theorem joint_dense {f : V n → V l} (ok : Safe f) (q x y : Vector n) :
    total (fun a => distSq (dense true (piece f q a) x) (dense true (piece f q a) y)) ≈ᵣ
      energy q * distSq x y := by
  have h := fun a => scale_dense (ok a) (on_piece f q a) x y
  exact (total_congr h).trans ((total_mul _ _).trans ((split_energy f q).mul (reflexive _)))

theorem joint_cd {f : V n → V l} (ok : Safe f) (q x y : Vector n) :
    total (fun a => distSq (cd x (piece f q a)) (cd y (piece f q a))) ≈ᵣ
      energy q * distSq x y :=
  (total_congr (fun a => dist_congr (fun i => (right_convolution (piece f q a) x i).symm)
    (fun i => (right_convolution (piece f q a) y i).symm))).trans (joint_dense ok q x y)

/-- Drive is synthesized without knowing h. Each row has one finite history. -/
def drive (B : Bank n m) (q : Vector n) (p : V n) (j : V m) :=
  dense true q (fun i => B i j) p
def readout (h : Vector m) (B : Bank n m) (q : Vector n) (p : V n) :=
  dot h (drive B q p)

theorem drive_slots (B : Bank n m) (r : Real) (t : Coeffs n) (p : V n) (j : V m) :
    drive B (realize r t) p j ≈ᵣ emit B r t p j :=
  dense_product true r t (fun i => B i j) p

theorem echo (h : Vector m) (B : Bank n m) (q : Vector n) (p : V n) :
    readout h B q p ≈ᵣ dense true q (feature h B) p := by
  obtain ⟨t,_,w⟩ := expansion (fun _ => True) q (fun _ _ d => False.elim (d True.intro))
  have e : ∀ j, drive B q p j ≈ᵣ emit B (q z) t p j := by
    intro j
    let x := fun i => B i j
    exact (dense_congr true (y:=x) (y':=x) (fun i => (w i).symm)
      (fun i => reflexive _) p).trans (drive_slots B (q z) t p j)
  have t0 := dot_congr (x:=h) (a:=h) (fun i => reflexive _) e
  have t1 := (pressure_product h B (q z) t p).trans (dense_product true (q z) t (feature h B) p).symm
  exact t0.trans (t1.trans (dense_congr true (y:=feature h B) (y':=feature h B)
    w (fun _ => reflexive _) p))

theorem recombine (f : V n → V l) (h : Vector m) (B : Bank n m) (q : Vector n) (j : V n) :
    total (fun a => readout h B (piece f q a) j) ≈ᵣ readout h B q j :=
  (total_congr (fun a => echo h B (piece f q a) j)).trans
    ((sum_product f q (feature h B) j).trans (echo h B q j).symm)

theorem scale {f : V n → V l} (ok : Safe f) (h g : Vector m) (B : Bank n m) (q : Vector n) :
    total (fun a => distSq (readout h B (piece f q a)) (readout g B (piece f q a))) ≈ᵣ
      energy q * distSq (feature h B) (feature g B) :=
  (total_congr (fun a => dist_congr (echo h B (piece f q a)) (echo g B (piece f q a)))).trans
    (joint_dense ok q (feature h B) (feature g B))

theorem tower_scale (k : Nat) (h g : Vector m) (B : Bank (stage k) m) (q : Vector (stage k)) :
    total (fun a => distSq (readout h B (piece (color k) q a))
      (readout g B (piece (color k) q a))) ≈ᵣ energy q * distSq (feature h B) (feature g B) :=
  scale (f:=color k) (band_compatible k) h g B q

theorem joint_scale (k : Nat) (h g : Vector m) (B : Bank (stage k) m)
    (r : Real) (t : Coeffs (stage k)) {S : V (stage k) → Prop} (v : Shape S t) :
    total (fun a => distSq (readout h B (piece (color k) (realize r t) a))
      (readout g B (piece (color k) (realize r t) a))) ≈ᵣ
      (r*r + Real.weight t) * distSq (feature h B) (feature g B) :=
  (tower_scale k h g B (realize r t)).trans ((realize_energy r v).mul (reflexive _))

end SedenionPG32.CD.Passes
