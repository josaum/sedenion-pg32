import SedenionPG32.CDObserve
namespace SedenionPG32.CD.IQ
open V Real Passes
variable {n m l : Level}

abbrev Plane := Level.next .base
def pair (a b : Real) : Vector Plane
  | lo _ => a
  | hi _ => b

def atRow (x : Signal n) (i : V n) := pair (x.re i) (x.im i)
def gainSq (g : IQ Real) := g.re*g.re + g.im*g.im

/-- Right multiplication by a complex scalar in the two-dimensional plane.
    Writing the products in the order used in cd makes the identity literal. -/
def adjust (g : IQ Real) (x : Signal n) : Signal n :=
  ⟨fun i => x.re i*g.re + -(g.im*x.im i),fun i => g.im*x.re i + x.im i*g.re⟩

theorem row_cd (g : IQ Real) (x : Signal n) (i : V n) (j : V Plane) :
    atRow (adjust g x) i j ≈ᵣ cd (atRow x i) (pair g.re g.im) j := by
  cases j <;> rename_i u <;> cases u <;> exact reflexive _

theorem plane_free : Compatible (fun _ : V Plane => True) := by
  unfold Compatible Anti; decide +kernel

theorem row_scale (g : IQ Real) (x y : Signal n) (i : V n) :
    distSq (atRow (adjust g x) i) (atRow (adjust g y) i) ≈ᵣ
    gainSq g * distSq (atRow x i) (atRow y i) := by
  have p := fun j => (row_cd g x i j).trans
      (right_convolution (pair g.re g.im) (atRow x i) j).symm
  have q := fun j => (row_cd g y i j).trans
      (right_convolution (pair g.re g.im) (atRow y i) j).symm
  exact (dist_congr p q).trans (scale_dense plane_free (q:=pair g.re g.im)
    (fun _ _ h => False.elim (h True.intro)) _ _)

theorem rows (x y : Signal n) :
    total (fun i => distSq (atRow x i) (atRow y i)) ≈ᵣ dist x y :=
  total_add (fun i => (x.re i + -y.re i)*(x.re i + -y.re i))
    (fun i => (x.im i + -y.im i)*(x.im i + -y.im i))

theorem gain_scale (g : IQ Real) (x y : Signal n) :
    dist (adjust g x) (adjust g y) ≈ᵣ gainSq g * dist x y := by
  let a := fun i => distSq (atRow x i) (atRow y i)
  have p := total_congr (fun i => (row_scale g x y i).trans (mulC (gainSq g) (a i)))
  exact (rows _ _).symm.trans (p.trans ((total_mul a (gainSq g)).trans
    ((mulC _ _).trans ((reflexive _).mul (rows x y)))))

/-- The scalar can vary by pass, provided its squared gain is common
    and the same scalar is applied to both members of a comparison. -/
theorem calibrated {f : V n → V l} (ok : Safe f)
    (h g : Signal m) (B : Carriers n m) (q : Vector n)
    (c : V l → IQ Real) (G : Real) (w : ∀ a, gainSq (c a) ≈ᵣ G) :
    total (fun a => dist (adjust (c a) (receive h B (piece f q a)))
      (adjust (c a) (receive g B (piece f q a)))) ≈ᵣ
    G * (energy q * dist (response h B) (response g B)) := by
  let x := fun a => receive h B (piece f q a)
  let y := fun a => receive g B (piece f q a)
  have e := total_congr (fun a => (gain_scale (c a) (x a) (y a)).trans
    (((w a).mul (reflexive _)).trans (mulC _ _)))
  exact e.trans ((total_mul _ _).trans
    ((mulC _ _).trans ((reflexive _).mul (joint ok h g B q))))

theorem unit_phase (k : Nat) (h g : Signal m) (B : Carriers (stage k) m)
    (q : Vector (stage k)) (c : Tag k → IQ Real) (w : ∀ a, gainSq (c a) ≈ᵣ 1) :
    total (fun a => dist (adjust (c a) (receive h B (piece (color k) q a)))
      (adjust (c a) (receive g B (piece (color k) q a)))) ≈ᵣ
    energy q * dist (response h B) (response g B) :=
  (calibrated (f:=color k) (band_compatible k) h g B q c 1 w).trans (mulI _)

end SedenionPG32.CD.IQ
