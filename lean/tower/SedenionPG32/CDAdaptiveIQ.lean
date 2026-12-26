import SedenionPG32.CDPlanner

/- Convert the computed plan to the existing binary signal interface. Only
   the demanded imaginary coordinates must form a clique in each output.
   An unused output has zero multiplier. A scalar alone uses label zero. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Adaptive
open V Passes Real
variable {k : Nat} {n : Level} {S : V (stage k) → Prop} [DecidablePred S]

theorem hasIndex (k a : Nat) (h : a < 2^k) : ∃ t : Tag k, index t = a :=
  (index_numbers _).onto _ (by rw [depth_level]; exact h)

def encode (k a : Nat) : Tag k :=
  if h : a < 2^k then (Sparse.Action.choose (fun t => index t = a) (hasIndex k a h)).val
  else z

theorem encoded (k a : Nat) (h : a < 2^k) : index (encode k a) = a := by
  unfold encode; rw [dite_eq_left h]
  exact (Sparse.Action.choose (fun t => index t = a) (hasIndex k a h)).property

def route (k : Nat) (S : V (stage k) → Prop) [DecidablePred S] (i : V (stage k)) : Tag k :=
  if i = z then z else encode k ((plan k S).2 i)

theorem label {i : V (stage k)} (a : S i) (u : i ≠ z) :
    index (route k S i) = (plan k S).2 i := by
  have p := planSpec k S
  have h := Nat.lt_of_lt_of_le (p.1 i ⟨a,u⟩).1 (p.2.2 _ (bands k S))
  unfold route; rw [ite_eq_right u]
  exact encoded _ _ h

theorem idle {q : Vector (stage k)} (p : On S q) (a : Tag k)
    (b : (plan k S).1 ≤ index a) (d : a ≠ z ∨ Active S) :
    Null (piece (route k S) q a) := by
  have nz0 : a ≠ z := by
    rcases d with w|⟨i,v,u⟩
    · exact w
    intro e
    rw [e,index_z] at b
    exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_le ((planSpec k S).1 i ⟨v,u⟩).1 b)
  intro i
  unfold piece
  by_cases h : route k S i = a
  · rw [ite_eq_left h]
    have u : i ≠ z := by
      intro e; subst i; unfold route at h; rw [ite_eq_left rfl] at h; exact nz0 h.symm
    apply p i u; intro t
    have e := label t u
    rw [h] at e
    exact Nat.not_lt_of_ge b (e.symm ▸ ((planSpec k S).1 i ⟨t,u⟩).1)
  rw [ite_eq_right h]; exact reflexive _

theorem localScale {q : Vector (stage k)} (p : On S q) (a : Tag k)
    (x y : Vector (stage k)) :
    distSq (dense true (piece (route k S) q a) x) (dense true (piece (route k S) q a) y) ≈ᵣ
      energy (piece (route k S) q a) * distSq x y := by
  let T (i : V (stage k)) := S i ∧ route k S i = a
  have td : DecidablePred T := fun _ => by unfold T; infer_instance
  have ok : Compatible T := by
    intro i j v w u t ne
    apply ((planSpec k S).1 i ⟨v.1,u⟩).2 j ⟨w.1,t⟩ _ ne
    exact (label v.1 u).symm.trans ((congrArg index (v.2.trans w.2.symm)).trans (label w.1 t))
  apply scale_dense ok _ x y
  intro i u e; unfold piece
  by_cases h : route k S i = a
  · rw [ite_eq_left h]; exact p i u (fun v => e ⟨v,h⟩)
  rw [ite_eq_right h]; exact reflexive _

theorem denseScale {q : Vector (stage k)} (p : On S q) (x y : Vector (stage k)) :
    total (fun a => distSq (dense true (piece (route k S) q a) x)
      (dense true (piece (route k S) q a) y)) ≈ᵣ energy q * distSq x y :=
  (total_congr (fun a => localScale p a x y)).trans
    ((total_mul _ _).trans ((split_energy (route k S) q).mul (reflexive _)))

theorem recover {q : Vector (stage k)} (h : IQ.Signal n) (B : IQ.Carriers (stage k) n) :
    IQ.Equal (IQ.merge (fun a => IQ.receive h B (piece (route k S) q a)))
      (IQ.act (IQ.response h B) q) := by
  have t := IQ.recombine (route k S) h B q
  have e := IQ.echo_cd h B q
  exact ⟨fun i => (t.1 i).trans (e.1 i),fun i => (t.2 i).trans (e.2 i)⟩

theorem measure {q : Vector (stage k)} (p : On S q)
    (h g : IQ.Signal n) (B : IQ.Carriers (stage k) n) :
    total (fun a => IQ.dist (IQ.receive h B (piece (route k S) q a))
      (IQ.receive g B (piece (route k S) q a))) ≈ᵣ
      energy q * IQ.dist (IQ.response h B) (IQ.response g B) := by
  let u := fun h a => IQ.receive h B (piece (route k S) q a)
  have d := total_add (fun a => distSq (u h a).re (u g a).re)
    (fun a => distSq (u h a).im (u g a).im)
  have l := (total_congr (fun a => dist_congr (IQ.first h B (piece (route k S) q a))
    (IQ.first g B (piece (route k S) q a)))).trans
    (denseScale p (IQ.response h B).re (IQ.response g B).re)
  have r := (total_congr (fun a => dist_congr (IQ.second h B (piece (route k S) q a))
    (IQ.second g B (piece (route k S) q a)))).trans
    (denseScale p (IQ.response h B).im (IQ.response g B).im)
  exact d.trans ((l.add r).trans (Real.dist _ _ _).symm)

end SedenionPG32.CD.Adaptive
