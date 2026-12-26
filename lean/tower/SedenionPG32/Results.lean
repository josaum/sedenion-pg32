import SedenionPG32.CDRightGraph

set_option backward.isDefEq.respectTransparency false

/- Public results. See the separate reference module in ComparatorChallenges. -/

namespace SedenionPG32.CD.Real
open V
variable {n : Level}

theorem two_sided (S : V n → Prop) [DecidablePred S] : TwoSided S ↔ Compatible S := by
  apply Iff.trans (dense_both S)
  have e := (dense_iff false S).trans (free_iff false S)
  have f := (dense_iff true S).trans (free_iff true S)
  exact ⟨fun t => e.mp t.1,fun t => ⟨e.mpr t,f.mpr t⟩⟩

end SedenionPG32.CD.Real

namespace SedenionPG32.CD.Universal
open GL Incidence

theorem rigidity (k : Nat) (f r : V (stage k) → V (stage k))
    (lin : ∀ x y, f (x ⊹ y) = f x ⊹ f y)
    (left : ∀ x, r (f x) = x) (right : ∀ x, f (r x) = x) :
    (∀ x y, Joined k x y ↔ Joined k (f x) (f y)) ↔
    ∃ a : Frame, (∀ x, f x = (matrix a).act k x) ∧
      ∀ b : Frame, (∀ x, f x = (matrix b).act k x) → b = a := by
  constructor
  · intro h
    let s : Symmetry k := ⟨f,r,lin,left,right,fun x y =>
      (joined_iff k x y).symm.trans ((h x y).trans (joined_iff _ _ _))⟩
    obtain ⟨a,e⟩ := (GL.order k).2.1 s
    exact ⟨a,e,fun b p => (GL.order k).2.2 b a (fun x => (p x).symm.trans (e x))⟩
  · rintro ⟨a,e,_⟩ x y
    rw [e x,e y]
    exact (joined_iff k x y).trans (((Symmetry.lift (matrix a) k).adj x y).trans
       (joined_iff k _ _).symm)

end SedenionPG32.CD.Universal

namespace SedenionPG32.CD.Universal
open GL Incidence

/-- Universal statement. All types being counted are explicit finite codes.
    Theorems classify, orbit_iff, realized and cell_distinct identify their meaning. -/
theorem universal (k : Nat) :
    (∀ (S : Support k) [DecidablePred S], FreeCell k S ↔
       ∃ t, Classifies k S t ∧ ∀ v, Classifies k S v → v = t) ∧
    (∀ (S T : Support k) u v, Classifies k S u → Classifies k T v →
       (Related k S T ↔ u = v)) ∧
    (∀ t : Label k, ∃ c : Cell k, FreeCell k (cell k c) ∧ Classifies k (cell k c) t) ∧
    (∀ t : Label k, Fiber (label k) t (mult k t) ∧ (mult k t = 1 ∨ mult k t = 7)) ∧
    Size (Cell k) (2^(k+3+1) - (k+3) + 2) ∧
    Size (Label k) (2^(k+2) - (k+3) + 2) ∧
    Size (Slice (mult k) 1) (2^(k+1)-(k+1)) ∧
    Size (Slice (mult k) 7) (2^(k+1)) ∧
    Size Frame 168 :=
  ⟨fun S _ => classify k S,fun _ _ _ _ => orbit_iff,realized k,
   fun t => ⟨fibers k t,one_seven k t⟩,(census k).1,count k,fixed_count k,seven_count k,frame_count⟩

end SedenionPG32.CD.Universal

namespace SedenionPG32.CD.Sparse.Action

/-- No XOR closure, no equality test on real coefficients, either side of the product. -/
theorem universal (k : Nat) :
    (∀ (S : Pred k) [DecidablePred S], FreeSupport k S ↔
       ∃ t, Classifies k S t ∧ ∀ v, Classifies k S v → v = t) ∧
    (∀ (S T : Pred k) u v, Classifies k S u → Classifies k T v →
       (Orbit S T ↔ u = v)) ∧
    (∀ t : Label k, ∃ c : Code k, FreeSupport k (axes k c) ∧ Classifies k (axes k c) t) ∧
    (∀ t : Label k, GL.Fiber (label k) t (width k t) ∧ Allowed (width k t)) ∧
    Size (Code k) (tally k) ∧ Size (Label k) (orbitCount k) ∧
    (tally (k+1) + 1 = 4 * tally k + 2^(k+3+1)) ∧
    (orbitCount (k+1) + 1 = 4 * orbitCount k + 2^(k+1+1)) ∧
    (3 * (orbitCount k + 2^(k+1)) = 32 * 4^k + 1) :=
  ⟨fun S _ => classify k S,fun _ _ _ _ => orbit_iff,realized k,
   fun t => ⟨fibers k t,sizes k t⟩,number k,count k,Sparse.recStep k,recStep k,formula k⟩

end SedenionPG32.CD.Sparse.Action

namespace SedenionPG32.CD.Passes
open V Sparse.Action

theorem optimal (k : Nat) : Size (Tag k) (2^k) ∧ Covers k (band k) ∧
    (∀ a, Real.TwoSided (band k a)) ∧
    ∀ (X : Type) (m : Nat) (S : X → V (stage k) → Prop), Size X m →
      (∀ x, Real.TwoSided (S x)) →
      (∀ i, i ≠ z → ∃ x, S x i) → 2^k ≤ m := by
  refine ⟨count k,⟨band_compatible k,fun i _ => ⟨color k i,rfl⟩⟩,band_free k,?_⟩
  intro X m S p h u
  refine lower_bound k p (S:=S) ⟨?_,u⟩
  -- Necessity only uses finite lists already known to lie in the support.
  -- No membership decision for an arbitrary competing cover is needed.
  intro x
  apply (Real.free_iff false (S x)).mp
  intro r t v ne y e
  have a := ((Real.dense_both (S x)).mp (h x)).1
  exact a (Real.realize r t) (Real.realize_on r v)
    (fun f => ne ((Real.null_iff r v).mp f)) y
    (fun i => (Real.dense_product false r t y i).trans (e i))

end SedenionPG32.CD.Passes

namespace SedenionPG32.CD.Passes
open V Real
variable {m : Level}

theorem joint_scale (k : Nat) (h g : Vector m) (B : Bank (stage k) m)
    (r : Real) (t : Coeffs (stage k)) {S : V (stage k) → Prop} (v : Shape S t) :
    total (fun a => distSq (readout h B (piece (color k) (realize r t) a))
      (readout g B (piece (color k) (realize r t) a))) ≈ᵣ
      (r*r + Real.weight t) * distSq (feature h B) (feature g B) :=
  (tower_scale k h g B (realize r t)).trans ((realize_energy r v).mul (reflexive _))

end SedenionPG32.CD.Passes

namespace SedenionPG32.CD.IQ
open V Real Passes
variable {m : Level}

theorem tower (k : Nat) (h g : Signal m) (B : Carriers (stage k) m) (q : Vector (stage k)) :
    Equal (merge (fun a => receive h B (piece (color k) q a))) (act (response h B) q) ∧
    total (fun a => dist (receive h B (piece (color k) q a))
      (receive g B (piece (color k) q a))) ≈ᵣ energy q * dist (response h B) (response g B) := by
  have p := recombine (color k) h B q
  have e := echo_cd h B q
  exact ⟨⟨fun i => (p.1 i).trans (e.1 i),fun i => (p.2 i).trans (e.2 i)⟩,
    joint (f:=color k) (band_compatible k) h g B q⟩

end SedenionPG32.CD.IQ

namespace SedenionPG32.CD.IQ
open V Real Passes
variable {m : Level}

theorem unit_phase (k : Nat) (h g : Signal m) (B : Carriers (stage k) m)
    (q : Vector (stage k)) (c : Tag k → IQ Real) (w : ∀ a, gainSq (c a) ≈ᵣ 1) :
    total (fun a => dist (adjust (c a) (receive h B (piece (color k) q a)))
      (adjust (c a) (receive g B (piece (color k) q a)))) ≈ᵣ
    energy q * dist (response h B) (response g B) :=
  (calibrated (f:=color k) (band_compatible k) h g B q c 1 w).trans (mulI _)

end SedenionPG32.CD.IQ

namespace SedenionPG32.CD.RightGraph
variable {n : Level}

/-- The scalar-extended right graph tests freedom against the entire algebra. -/
theorem ambient (S : V n → Prop) [DecidablePred S] : Real.TwoSided S ↔ Clique S :=
  (Real.two_sided S).trans (iff_compatible S).symm

end SedenionPG32.CD.RightGraph
