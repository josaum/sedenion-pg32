import SedenionPG32.CDIQ
namespace SedenionPG32.CD
namespace Real
open V
variable {n : Level}

theorem energy_pos (x : Vector n) : PositiveName (energy x) := by
  induction n with
  | base => exact square_pos (x pt)
  | next n ih => exact (ih (low x)).add (ih (high x))

theorem extract {x y : Real} (a : PositiveName x) (b : PositiveName y) (p : x+y ≈ᵣ 0) :
    x ≈ᵣ 0 ∧ y ≈ᵣ 0 :=
  ⟨zero_part a b p,zero_part b a ((addC _ _).trans p)⟩

theorem energy_zero (x : Vector n) : energy x ≈ᵣ 0 ↔ Null x := by
  constructor
  · induction n with
    | base =>
      intro e i; cases i
      exact tight (fun h => (h.mul h).nonzero e)
    | next n ih =>
      intro e i
      have u := extract (energy_pos (low x)) (energy_pos (high x)) e
      cases i with
      | lo j => exact ih _ u.1 j
      | hi j => exact ih _ u.2 j
  · intro h
    exact total_null (x:=fun j => x j*x j) (fun j => ((h j).mul (h j)).trans (mulZ _))

theorem sub_zero (a b : Real) : a + -b ≈ᵣ 0 ↔ a ≈ᵣ b := by
  constructor
  · intro h
    have p := ((reflexive a).add ((addC (-b) b).trans (addN b))).trans (addZ _)
    exact p.symm.trans ((addA _ _ _).symm.trans
      ((h.add (reflexive b)).trans (left_zero _)))
  · intro h; exact (h.add (reflexive _)).trans (addN b)

theorem dist_zero (x y : Vector n) : distSq x y ≈ᵣ 0 ↔ ∀ j, x j ≈ᵣ y j := by
  apply Iff.trans (energy_zero (subVec x y))
  exact ⟨fun h j => (sub_zero _ _).mp (h j),fun h j => (sub_zero _ _).mpr (h j)⟩

end Real
namespace IQ
open Real Passes
variable {n m l : Level}

theorem distance_zero (x y : Signal n) : dist x y ≈ᵣ 0 ↔ Equal x y := by
  constructor
  · intro p
    have a := extract (energy_pos (subVec x.re y.re)) (energy_pos (subVec x.im y.im)) p
    exact ⟨(dist_zero _ _).mp a.1,(dist_zero _ _).mp a.2⟩
  · rintro ⟨a,b⟩
    exact (((dist_zero _ _).mpr a).add ((dist_zero _ _).mpr b)).trans (addZ _)

/-- Observability on bank responses for every nonzero multiplier.
    In particular, no inverse of the full Cayley–Dickson multiplier is used. -/
theorem separates {f : V n → V l} (ok : Safe f) (h g : Signal m) (B : Carriers n m)
    (q : Vector n) (d : ¬Null q) :
    (∀ a, Equal (receive h B (piece f q a)) (receive g B (piece f q a))) ↔
    Equal (response h B) (response g B) := by
  constructor
  · intro u
    have p := total_null (x:=fun a =>
      dist (receive h B (piece f q a)) (receive g B (piece f q a)))
      (fun a => (distance_zero _ _).mpr (u a))
    apply (distance_zero _ _).mp
    exact Real.domain (fun e => d ((energy_zero q).mp e)) ((joint ok h g B q).symm.trans p)
  · intro p a
    let t := piece f q a
    have lift : ∀ {x y : Vector n}, (∀ i, x i ≈ᵣ y i) → ∀ i, dense true t x i ≈ᵣ dense true t y i :=
      fun e i => dense_congr _ (fun j => reflexive (t j)) e i
    exact ⟨fun i => (first h B t i).trans ((lift p.1 i).trans (first g B t i).symm),
      fun i => (second h B t i).trans ((lift p.2 i).trans (second g B t i).symm)⟩

end IQ
end SedenionPG32.CD
