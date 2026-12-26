import SedenionPG32.CDAdaptiveIQ

set_option backward.isDefEq.respectTransparency false

/- Results for adaptive demands, extending the original tower package. -/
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
        (t = u ∧ i ≠ j) ∨ (Flip t u ∧ i = j))) := by
  refine ⟨attachOnto d k,fun t u i j => attachEq t u i j,?_,?_⟩
  · intro t u i j a b; exact cartesian t u a b
  intro t u i j a b
  have p := cartesian t u a b
  refine ((edgeAnti (attachNZ t a) (attachNZ u b)).trans p).trans ?_
  have h : Anti i j ↔ i ≠ j :=
    ⟨fun w e => antiDiag i (e ▸ w),octonions i j trivial trivial a b⟩
  exact ⟨fun v => v.imp (fun r => ⟨r.1,h.mp r.2⟩) id,
    fun v => v.imp (fun r => ⟨r.1,h.mpr r.2⟩) id⟩

theorem cycle_gap (r : Nat) :
    Size {x // demand r x} (7 * 2^r) ∧
    (∀ t u i j, RightGraph.Edge (node r t i) (node r u j) ↔ t = u ∧ Near i j) ∧
    Minimum (demand r) (4 * 2^r) ∧ Maximum (demand r) (3 * 2^r) := by
  refine ⟨demandSize r,?_,⟨?_,fun _ => lower⟩,realized r,fun _ => ceiling⟩
  · intro t u i j
    exact (edgeAnti (nz t i) (nz u j)).trans (induced t u i j)
  have e : 2^(2+r) = 4 * 2^r := by
    induction r with
    | zero => exact (Nat.mul_one _).symm
    | succ r ih => rw [Nat.add_succ,dbl,ih,dbl,Nat.mul_add]
  exact e ▸ bands (2+r) (demand r)

theorem threshold (k : Nat) : Tight k ↔ k ≤ 1 := by
  refine ⟨?_,small k⟩
  intro h
  cases Nat.lt_or_ge k 2 with
  | inl e => exact Nat.le_of_lt_succ e
  | inr e =>
    obtain ⟨r,w⟩ := Nat.le.dest e
    exact False.elim (fails r (w.symm ▸ h))

theorem exact_plan (k : Nat) (S : V (stage k) → Prop) [DecidablePred S] :
    Minimum S (plan k S).1 ∧
    Legal (required S) (plan k S).1 (plan k S).2 ∧
    (∀ a : Fin (plan k S).1, Real.TwoSided (pieceSet S (plan k S).2 a)) ∧
    (∀ i, S i → i ≠ z → index (route k S i) = (plan k S).2 i) := by
  obtain ⟨p,b⟩ := planSpec k S
  refine ⟨⟨legalCover p,b.2⟩,p,pieceFree p,?_⟩
  intro i a u
  unfold route; rw [ite_eq_right u]
  exact encoded _ _ (Nat.lt_of_lt_of_le (p i ⟨a,u⟩).1 (b.2 _ (bands k S)))

theorem planned_iq (k : Nat) (S : V (stage k) → Prop) [DecidablePred S]
    {n : Level} (h g : IQ.Signal n) (B : IQ.Carriers (stage k) n)
    (q : Real.Vector (stage k)) (p : Real.On S q) :
    IQ.Equal (IQ.merge (fun a => IQ.receive h B (piece (route k S) q a)))
      (IQ.act (IQ.response h B) q) ∧
    Real.total (fun a => IQ.dist (IQ.receive h B (piece (route k S) q a))
      (IQ.receive g B (piece (route k S) q a))) ≈ᵣ
      Real.energy q * IQ.dist (IQ.response h B) (IQ.response g B) ∧
    (∀ a, (plan k S).1 ≤ index a → (a ≠ z ∨ Active S) → Real.Null (piece (route k S) q a)) := by
  have a := IQ.recombine (route k S) h B q
  have b := IQ.echo_cd h B q
  exact ⟨⟨fun i => (a.1 i).trans (b.1 i),fun i => (a.2 i).trans (b.2 i)⟩,
    measure p h g B,idle p⟩

end SedenionPG32.CD.Adaptive
