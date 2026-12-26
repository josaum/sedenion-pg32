import SedenionPG32.SparseRoom

namespace SedenionPG32.CD.Sparse
open V Scalar
variable {n m : Level} {R : Type} [Scalar R]

def high : V (.next n) → Bool
  | lo _ => false
  | hi _ => true

def part (b : Bool) : Terms (.next n) R → Terms (.next n) R
  | [] => []
  | (i,a) :: t => if high i = b then (i,a) :: part b t else part b t

omit [Scalar R] in
theorem validPart (b : Bool) (S T : V (.next n) → Prop)
    (keep : ∀ i, S i → high i = b → T i)
    (t : Terms (.next n) R) (v : Shape S t) : Shape T (part b t) := by
  induction t generalizing S T with
  | nil => exact True.intro
  | cons q t ih =>
    obtain ⟨i,a⟩ := q
    obtain ⟨d,s,w⟩ := v
    rw [part]
    by_cases p : high i = b
    · rw [ite_eq_left p]
      exact ⟨d,keep i s p,ih _ _ (fun j x h => ⟨keep j x.1 h,x.2⟩) w⟩
    · rw [ite_eq_right p]
      exact ih _ _ (fun j x h => keep j x.1 h) w

theorem reorder (a b c : R) : a + (b+c) = b + (a+c) := by
  rw [← addA, addC a b, addA]

theorem partWeight (t : Terms (.next n) R) :
    weight t = weight (part false t) + weight (part true t) := by
  induction t with
  | nil => exact (addZ _).symm
  | cons p t ih =>
    obtain ⟨i,a⟩ := p
    cases i with
    | lo i =>
      change a*a + weight t = a*a + weight (part false t) + weight (part true t)
      rw [ih,addA]
    | hi i =>
      change a*a + weight t = weight (part false t) + (a*a + weight (part true t))
      rw [ih,reorder]

theorem partMix (t : Terms (.next n) R) (x : Vec (.next n) R) (p : V (.next n)) :
    rightMix t x p = rightMix (part false t) x p + rightMix (part true t) x p := by
  induction t with
  | nil => exact (addZ _).symm
  | cons u t ih =>
    obtain ⟨i,a⟩ := u
    cases i with
    | lo i =>
      change a * rightUnit (lo i) x p + rightMix t x p =
        a * rightUnit (lo i) x p + rightMix (part false t) x p + rightMix (part true t) x p
      rw [ih,addA]
    | hi i =>
      change a * rightUnit (hi i) x p + rightMix t x p = rightMix (part false t) x p +
        (a * rightUnit (hi i) x p + rightMix (part true t) x p)
      rw [ih,reorder]

/-- The same taps, carrier bank and gain must be used in both passes. -/
theorem recombine (h : Vec m R) (bank : Bank (.next n) m R) (r : R)
    (t : Terms (.next n) R) (p : V (.next n)) :
    pressure h bank r t p =
      pressure h bank r (part false t) p + pressure h bank 0 (part true t) p := by
  rw [pressureProduct,pressureProduct,pressureProduct]
  unfold rightProduct
  rw [mulZ,zeroA,partMix t,addA]

/-- Both halves of a sedenion are safe supports, even though the upper
    one is generally not closed under XOR. -/
theorem sideOK (b : Bool) :
    Compatible (fun i : V (stage 1) => high i = b) := by
  apply (split (k:=0) _).mpr
  refine ⟨compatible_mono (fun _ _ => True.intro) octonions,
    compatible_mono (fun _ _ => True.intro) octonions,?_⟩
  intro i j a c
  have e : false = true := Eq.trans a (Eq.symm c)
  cases e

/-- Retaining the two raw vectors gives a single squared distance factor
    for EVERY sedenion, even when their sum would suffer cancellation. -/
theorem jointScale (h g : Vec m R) (bank : Bank (stage 1) m R)
    (r : R) (t : Terms (stage 1) R) (S : V (stage 1) → Prop) (v : Shape S t) :
    distSq (pressure h bank r (part false t)) (pressure g bank r (part false t)) +
    distSq (pressure h bank 0 (part true t)) (pressure g bank 0 (part true t)) =
    (r*r + weight t) * distSq (feature h bank) (feature g bank) := by
  have valid (b : Bool) : Shape (fun i => high i = b) (part b t) :=
    validPart b S _ (fun _ _ e => e) t v
  rw [pressureScale _ (sideOK false) _ _ _ _ _ (valid false),
      pressureScale _ (sideOK true) _ _ _ _ _ (valid true), mulZ, zeroA,
      ← distR, addA, ← partWeight]

end SedenionPG32.CD.Sparse
