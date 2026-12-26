import SedenionPG32.SparseGram

/- One acquisition time per output, with the same finite linear response for
   all rows. A lag vector contains the actual past samples at the chosen
   instant, including sign and phase. The bank can be arbitrary. -/
namespace SedenionPG32.CD.Sparse
open Scalar
variable {n m : Level} {R : Type} [Scalar R]

/-- bank i j is the sample of carrier i at lag j, in index order.
    The bank may have more taps than there are coordinates. -/
abbrev Bank (n m : Level) (R : Type) := V n → V m → R

/-- Calibrated transfer coordinates from the actual room taps. -/
def feature (h : Vec m R) (bank : Bank n m R) (i : V n) : R :=
  dot h (bank i)

/-- Row p of the emitted history, computed without access to h. -/
def emit (bank : Bank n m R) (r : R) (t : Terms n R) (p : V n) (j : V m) : R :=
  rightProduct r t (fun i => bank i j) p

/-- Microphone pressure is a finite convolution at the selected sample.
    No spectrum or calibrated feature vector is an input to this definition. -/
def pressure (h : Vec m R) (bank : Bank n m R) (r : R) (t : Terms n R) (p : V n) :=
  dot h (emit bank r t p)

theorem dotPhase (h u : Vec m R) (b : Bool) :
    dot h (fun j => phase b (u j)) = phase b (dot h u) := by
  cases b
  · rfl
  · exact dotNeg h u

theorem silence (h : Vec m R) : dot h (fun _ => 0) = 0 := by
  have e := dotMul (0 : R) h h
  rw [mulZ] at e
  exact (dotEq (fun _ => rfl) (fun j => (mulZ (h j)).symm)).trans e

theorem mixPressure (h : Vec m R) (bank : Bank n m R) (t : Terms n R) (p : V n) :
    dot h (fun j => rightMix t (fun i => bank i j) p) = rightMix t (feature h bank) p := by
  induction t with
  | nil => exact silence h
  | cons q t ih =>
    obtain ⟨i,a⟩ := q
    change dot h (fun j => a * phase (s (i ⊹ p) i) (bank (i ⊹ p) j) +
      rightMix t (fun v => bank v j) p) = a * rightUnit i (feature h bank) p +
      rightMix t (feature h bank) p
    rw [dotAdd, dotMul, dotPhase h (bank (i ⊹ p)), ih]
    rfl

/-- The channel supplies each sum over taps. This equality requires no
    freeness hypothesis, including for deliberately singular products. -/
theorem pressureProduct (h : Vec m R) (bank : Bank n m R) (r : R) (t : Terms n R)
    (p : V n) : pressure h bank r t p = rightProduct r t (feature h bank) p := by
  change dot h (fun j => r * bank p j + rightMix t (fun i => bank i j) p) = _
  rw [dotAdd, dotMul, mixPressure]
  rfl

def delta (x y : Vec n R) (i : V n) := x i + -y i
def distSq (x y : Vec n R) := dot (delta x y) (delta x y)

theorem deltaFeature (h g : Vec m R) (bank : Bank n m R) (i : V n) :
    delta (feature h bank) (feature g bank) i = feature (delta h g) bank i := by
  unfold delta feature
  rw [dotSwap _ (bank i), dotSwap g, dotSwap (fun j => h j + -g j), dotAdd, dotNeg]

theorem deltaPressure (h g : Vec m R) (bank : Bank n m R) (r : R) (t : Terms n R)
    (i : V n) :
    delta (pressure h bank r t) (pressure g bank r t) i =
      rightProduct r t (feature (delta h g) bank) i :=
  (deltaFeature h g (emit bank r t) i).trans (pressureProduct _ _ _ _ i)

/-- For two steady channels and the same transmit bank and operand,
    separation in transfer coordinates has one exact squared multiplier. -/
theorem pressureScale (S : V n → Prop) (ok : Compatible S) (h g : Vec m R)
    (bank : Bank n m R) (r : R) (t : Terms n R) (v : Shape S t) :
    distSq (pressure h bank r t) (pressure g bank r t) =
    (r*r + weight t) * distSq (feature h bank) (feature g bank) := by
  unfold distSq
  rw [dotEq (deltaPressure h g bank r t) (deltaPressure h g bank r t),
    gramRight S ok r t v, dotEq (deltaFeature h g bank) (deltaFeature h g bank)]

end SedenionPG32.CD.Sparse
