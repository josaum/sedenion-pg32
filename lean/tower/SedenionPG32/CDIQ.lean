import SedenionPG32.CDManyPass

namespace SedenionPG32.CD
/-- Two real lanes. No complexification of the Cayley–Dickson multiplier. -/
structure IQ (α : Type) where
  re : α
  im : α

namespace IQ
open V Real Passes
variable {n m l : Level}

abbrev Signal (m : Level) := IQ (Vector m)
abbrev Carriers (n m : Level) := IQ (Bank n m)

/-- One selected FIR output sample. Inputs are in lag order, so the
    expression is a convolution sample, without complex conjugation. -/
def fir (h u : Signal m) : IQ Real :=
  ⟨dot h.re u.re + -dot h.im u.im, dot h.re u.im + dot h.im u.re⟩

def row (B : Carriers n m) (i : V n) : Signal m := ⟨B.re i,B.im i⟩

def response (h : Signal m) (B : Carriers n m) : Signal n :=
  ⟨fun i => (fir h (row B i)).re,fun i => (fir h (row B i)).im⟩

/-- The two transmitted lanes are specified before the channel is known. -/
def transmit (B : Carriers n m) (q : Vector n) (p : V n) : Signal m :=
  ⟨drive B.re q p,drive B.im q p⟩

def receive (h : Signal m) (B : Carriers n m) (q : Vector n) : Signal n :=
  ⟨fun p => (fir h (transmit B q p)).re,fun p => (fir h (transmit B q p)).im⟩

def dist (x y : Signal n) := distSq x.re y.re + distSq x.im y.im
def Equal (x y : Signal n) := (∀ i, x.re i ≈ᵣ y.re i) ∧ (∀ i, x.im i ≈ᵣ y.im i)
def act (x : Signal n) (q : Vector n) : Signal n := ⟨cd x.re q,cd x.im q⟩

theorem add_input (x y q : Vector n) (p : V n) :
    dense true q x p + dense true q y p ≈ᵣ dense true q (fun i => x i + y i) p :=
  ((switch q x p).add (switch q y p)).trans
    ((dense_add false x y q p).symm.trans (switch q (fun i => x i + y i) p).symm)

/-- Cross terms matter. Re(h*u) = hI*uI − hQ*uQ. -/
theorem first (h : Signal m) (B : Carriers n m) (q : Vector n) (p : V n) :
    (receive h B q).re p ≈ᵣ dense true q (response h B).re p :=
  ((echo h.re B.re q p).add (echo h.im B.im q p).neg).trans
    (dense_difference q (feature h.re B.re) (feature h.im B.im) p)

/-- Im(h*u) = hI*uQ + hQ*uI. -/
theorem second (h : Signal m) (B : Carriers n m) (q : Vector n) (p : V n) :
    (receive h B q).im p ≈ᵣ dense true q (response h B).im p :=
  ((echo h.re B.im q p).add (echo h.im B.re q p)).trans
    (add_input (feature h.re B.im) (feature h.im B.re) q p)

theorem echo_cd (h : Signal m) (B : Carriers n m) (q : Vector n) :
    Equal (receive h B q) (act (response h B) q) :=
  ⟨fun p => (first h B q p).trans (right_convolution q _ p),
   fun p => (second h B q p).trans (right_convolution q _ p)⟩

def merge (x : V l → Signal n) : Signal n :=
  ⟨fun i => total (fun a => (x a).re i),fun i => total (fun a => (x a).im i)⟩

theorem recombine (f : V n → V l) (h : Signal m) (B : Carriers n m) (q : Vector n) :
    Equal (merge (fun a => receive h B (piece f q a))) (receive h B q) := by
  constructor
  · intro p
    exact (total_congr (fun a => first h B (piece f q a) p)).trans
      ((sum_product f q (response h B).re p).trans (first h B q p).symm)
  · intro p
    exact (total_congr (fun a => second h B (piece f q a) p)).trans
      ((sum_product f q (response h B).im p).trans (second h B q p).symm)

theorem joint {f : V n → V l} (ok : Safe f) (h g : Signal m) (B : Carriers n m) (q : Vector n) :
    total (fun a => dist (receive h B (piece f q a)) (receive g B (piece f q a))) ≈ᵣ
      energy q * dist (response h B) (response g B) := by
  let x := fun a => (receive h B (piece f q a)).re
  let y := fun a => (receive g B (piece f q a)).re
  let u := fun a => (receive h B (piece f q a)).im
  let v := fun a => (receive g B (piece f q a)).im
  have p := total_add (fun a => distSq (x a) (y a)) (fun a => distSq (u a) (v a))
  have a := (total_congr (fun i => dist_congr
    (first h B (piece f q i)) (first g B (piece f q i)))).trans
      (joint_dense ok q (response h B).re (response g B).re)
  have b := (total_congr (fun i => dist_congr
    (second h B (piece f q i)) (second g B (piece f q i)))).trans
      (joint_dense ok q (response h B).im (response g B).im)
  exact p.trans ((a.add b).trans (Real.dist _ _ _).symm)

theorem tower (k : Nat) (h g : Signal m) (B : Carriers (stage k) m) (q : Vector (stage k)) :
    Equal (merge (fun a => receive h B (piece (color k) q a))) (act (response h B) q) ∧
    total (fun a => dist (receive h B (piece (color k) q a))
      (receive g B (piece (color k) q a))) ≈ᵣ energy q * dist (response h B) (response g B) := by
  have p := recombine (color k) h B q
  have e := echo_cd h B q
  exact ⟨⟨fun i => (p.1 i).trans (e.1 i),fun i => (p.2 i).trans (e.2 i)⟩,
    joint (f:=color k) (band_compatible k) h g B q⟩

end IQ
end SedenionPG32.CD
