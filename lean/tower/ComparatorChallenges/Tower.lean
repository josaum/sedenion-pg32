import SedenionPG32.CDRightGraph

set_option backward.isDefEq.respectTransparency false

/- Frozen statements for the nine public results. The reference module
   shares definitions and lower lemmas, never imports Results, and supplies
   checked proofs of its own. Review changes to this file independently. -/

namespace SedenionPG32.CD.Real
open V
variable {n : Level}

theorem two_sided (S : V n → Prop) [DecidablePred S] : TwoSided S ↔ Compatible S := by
  exact ⟨necessary S, sufficient S⟩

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
  · intro preserves
    have adj : ∀ x y, Adj k x y ↔ Adj k (f x) (f y) := by
      intro x y
      exact (joined_iff k x y).symm.trans ((preserves x y).trans (joined_iff _ _ _))
    let g : Symmetry k := ⟨f, r, lin, left, right, adj⟩
    obtain ⟨a,ha⟩ := (GL.order k).2.1 g
    refine ⟨a,ha,?_⟩
    intro b hb
    apply matrix_unique
    apply Symmetry.faithful k
    exact fun i => (hb i).symm.trans (ha i)
  · intro desc x y
    obtain ⟨a,e,_⟩ := desc
    have q := (Symmetry.lift (matrix a) k).adj x y
    erw [e x,e y]
    exact ((joined_iff k x y).trans q).trans (joined_iff k _ _).symm

end SedenionPG32.CD.Universal

namespace SedenionPG32.CD.Universal
open GL Incidence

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
    Size Frame 168 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun S _ => classify k S
  · intro S T u v p q
    exact orbit_iff p q
  · exact realized k
  · intro t
    exact And.intro (fibers k t) (one_seven k t)
  · exact (census k).1
  · exact count k
  · exact fixed_count k
  · exact seven_count k
  · exact (GL.order k).1

end SedenionPG32.CD.Universal

namespace SedenionPG32.CD.Sparse.Action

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
    (3 * (orbitCount k + 2^(k+1)) = 32 * 4^k + 1) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun S _ => classify k S
  · intro S T u v p q
    exact orbit_iff p q
  · intro t
    obtain ⟨c,h⟩ := onto k t
    letI := axesDec k c
    have witness : Classifies k (axes k c) t := ⟨c,fun _ _ => Iff.rfl,h⟩
    exact ⟨c,(classify k _).mpr ⟨t,witness,fun _ v => v.unique witness⟩,witness⟩
  · exact fun t => And.intro (fibers k t) (sizes k t)
  · exact number k
  · exact count k
  · exact Sparse.recStep k
  · exact recStep k
  · exact formula k

end SedenionPG32.CD.Sparse.Action

namespace SedenionPG32.CD.Passes
open V Sparse.Action

theorem optimal (k : Nat) : Size (Tag k) (2^k) ∧ Covers k (band k) ∧
    (∀ a, Real.TwoSided (band k a)) ∧
    ∀ (X : Type) (m : Nat) (S : X → V (stage k) → Prop), Size X m →
      (∀ x, Real.TwoSided (S x)) →
      (∀ i, i ≠ z → ∃ x, S x i) → 2^k ≤ m := by
  refine ⟨count k,?_,?_,?_⟩
  · exact ⟨band_compatible k,fun i _ => ⟨color k i,rfl⟩⟩
  · exact fun a => Real.sufficient _ (band_compatible k a)
  · intro X m S num safe cover
    exact lower_bound k num (S := S) ⟨fun x => Real.necessary _ (safe x),cover⟩

end SedenionPG32.CD.Passes

namespace SedenionPG32.CD.Passes
open V Real
variable {m : Level}

theorem joint_scale (k : Nat) (h g : Vector m) (B : Bank (stage k) m)
    (r : Real) (t : Coeffs (stage k)) {S : V (stage k) → Prop} (v : Shape S t) :
    total (fun a => distSq (readout h B (piece (color k) (realize r t) a))
      (readout g B (piece (color k) (realize r t) a))) ≈ᵣ
      (r*r + Real.weight t) * distSq (feature h B) (feature g B) := by
  have split := scale (f := color k) (band_compatible k) h g B (realize r t)
  exact split.trans ((realize_energy r v).mul (reflexive _))

end SedenionPG32.CD.Passes

namespace SedenionPG32.CD.IQ
open V Real Passes
variable {m : Level}

theorem tower (k : Nat) (h g : Signal m) (B : Carriers (stage k) m) (q : Vector (stage k)) :
    Equal (merge (fun a => receive h B (piece (color k) q a))) (act (response h B) q) ∧
    total (fun a => dist (receive h B (piece (color k) q a))
      (receive g B (piece (color k) q a))) ≈ᵣ energy q * dist (response h B) (response g B) := by
  constructor
  · have split := recombine (color k) h B q
    constructor
    · intro i
      exact (split.1 i).trans ((first h B q i).trans (right_convolution q _ i))
    · intro i
      exact (split.2 i).trans ((second h B q i).trans (right_convolution q _ i))
  · exact joint (f := color k) (band_compatible k) h g B q

end SedenionPG32.CD.IQ

namespace SedenionPG32.CD.IQ
open V Real Passes
variable {m : Level}

theorem unit_phase (k : Nat) (h g : Signal m) (B : Carriers (stage k) m)
    (q : Vector (stage k)) (c : Tag k → IQ Real) (w : ∀ a, gainSq (c a) ≈ᵣ 1) :
    total (fun a => dist (adjust (c a) (receive h B (piece (color k) q a)))
      (adjust (c a) (receive g B (piece (color k) q a)))) ≈ᵣ
    energy q * dist (response h B) (response g B) := by
  have same := calibrated (f := color k) (band_compatible k) h g B q c 1 w
  exact same.trans (mulI _)

end SedenionPG32.CD.IQ

namespace SedenionPG32.CD.RightGraph
variable {n : Level}

theorem ambient (S : V n → Prop) [DecidablePred S] : Real.TwoSided S ↔ Clique S := by
  constructor
  · intro h
    exact (iff_compatible S).mpr (Real.necessary S h)
  · intro h
    exact Real.sufficient S ((iff_compatible S).mp h)

end SedenionPG32.CD.RightGraph
