import SedenionPG32.CDAdaptiveIQ

set_option backward.isDefEq.respectTransparency false

/- Independent reference module for the adaptive statements. -/
namespace SedenionPG32.CD.Adaptive
open V Passes Real

theorem cube_law (d k : Nat) :
    (∀ x, ∃ t i, attach d k t i = x) ∧
    (∀ t u i j, attach d k t i = attach d k u j ↔ t = u ∧ i = j) ∧
    (∀ t u (i j : V (stage d)), i ≠ z → j ≠ z →
      (Anti (attach d k t i) (attach d k u j) ↔
        (t = u ∧ Anti i j) ∨ (Flip t u ∧ i = j))) ∧
    (∀ t u (i j : A), i ≠ z → j ≠ z →
      (RightGraph.Edge (attach 0 k t i) (attach 0 k u j) ↔
        (t = u ∧ i ≠ j) ∨ (Flip t u ∧ i = j))) :=
  ⟨attachOnto d k,fun t u i j => attachEq t u i j,
   fun t u _ _ a b => cartesian t u a b,fun t u _ _ a b => octProduct t u a b⟩

theorem cycle_gap (r : Nat) :
    Size {x // demand r x} (7 * 2^r) ∧
    (∀ t u i j, RightGraph.Edge (node r t i) (node r u j) ↔ t = u ∧ Near i j) ∧
    Minimum (demand r) (4 * 2^r) ∧ Maximum (demand r) (3 * 2^r) :=
  ⟨demandSize r,fun t u i j => graph t u i j,gap r⟩

theorem threshold (k : Nat) : Tight k ↔ k ≤ 1 := cutoff k

theorem exact_plan (k : Nat) (S : V (stage k) → Prop) [DecidablePred S] :
    Minimum S (plan k S).1 ∧
    Legal (required S) (plan k S).1 (plan k S).2 ∧
    (∀ a : Fin (plan k S).1, Real.TwoSided (pieceSet S (plan k S).2 a)) ∧
    (∀ i, S i → i ≠ z → index (route k S i) = (plan k S).2 i) :=
  ⟨(planSpec k S).2,(planSpec k S).1,pieceFree (planSpec k S).1,fun _ a u => label a u⟩

theorem planned_iq (k : Nat) (S : V (stage k) → Prop) [DecidablePred S]
    {n : Level} (h g : IQ.Signal n) (B : IQ.Carriers (stage k) n)
    (q : Real.Vector (stage k)) (p : Real.On S q) :
    IQ.Equal (IQ.merge (fun a => IQ.receive h B (piece (route k S) q a)))
      (IQ.act (IQ.response h B) q) ∧
    Real.total (fun a => IQ.dist (IQ.receive h B (piece (route k S) q a))
      (IQ.receive g B (piece (route k S) q a))) ≈ᵣ
      Real.energy q * IQ.dist (IQ.response h B) (IQ.response g B) ∧
    (∀ a, (plan k S).1 ≤ index a → (a ≠ z ∨ Active S) → Real.Null (piece (route k S) q a)) :=
  ⟨recover h B,measure p h g B,idle p⟩

end SedenionPG32.CD.Adaptive
