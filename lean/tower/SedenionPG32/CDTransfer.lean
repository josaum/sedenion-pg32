import SedenionPG32.CDExpose

/- The matching case of Gallai's lemma. Instead of taking a symmetric
   difference, peel the first edge of an alternating path. See Stehlík,
   Critical graphs with connected complements (2003), for the general
   cover-critical theorem and its relation to Gallai's matching lemma. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive

variable {k n : Nat} {S : V (stage k) → Prop} [DecidablePred S]
  {x y u v t : V (stage k)}

theorem singleInRest (h : Double S x y) (l : Single (minus (minus S x) y) u) :
    Double S u x := by
  have a : cost (minus (minus S u) x) ≤ cost (minus (minus (minus S x) y) u) + 1 :=
    addAxis y (fun _ w d => ⟨⟨⟨w.1.1,w.2⟩,d⟩,w.1.2⟩)
  exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans a l) 2) h

theorem reduceTwo (h : Double S x y) (p : Anti u v)
    (l : cost (minus (minus (minus (minus S x) y) u) v) + 1 ≤
      cost (minus (minus S x) y)) :
    Double (minus (minus S u) v) x y ∧ cost (minus (minus S u) v) < cost S := by
  let B := minus (minus S u) v
  have a : cost (minus (minus B x) y) ≤ cost (minus (minus (minus (minus S x) y) u) v) :=
    costMono (fun _ w => ⟨⟨⟨⟨w.1.1.1.1,w.1.2⟩,w.2⟩,w.1.1.1.2⟩,w.1.1.2⟩)
  have r : cost (minus (minus B x) y)+2+1 ≤ cost S :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.succ_le_succ a) l) 2) h
  have b : cost S ≤ cost B + 1 := addPair p (fun _ w d e => ⟨⟨w,d⟩,e⟩)
  have c : cost B ≤ cost (minus (minus B x) y) + 2 :=
    Nat.le_trans (addAxis x (fun _ w d => ⟨w,d⟩))
      (Nat.succ_le_succ (addAxis y (fun _ w d => ⟨w,d⟩)))
  exact ⟨Nat.le_of_succ_le_succ (Nat.le_trans r b),Nat.le_trans (Nat.succ_le_succ c) r⟩

theorem shiftBack (p : Anti v t) (a : Single S u)
    (b : Double (minus (minus S u) v) t x) : Double S u x := by
  let B := minus (minus S u) v
  have r : cost (minus (minus S u) x) ≤ cost (minus (minus B t) x) + 1 :=
    addPair p (fun _ w d e => ⟨⟨⟨w.1,d⟩,e⟩,w.2⟩)
  have w : cost B ≤ cost (minus S u) := costMono (fun _ e => e.1)
  exact Nat.le_trans (Nat.add_le_add_right r 2)
    (Nat.le_trans (Nat.succ_le_succ (Nat.le_trans b w)) a)

/-- If x and y can both be left single in an optimum, any other exposable
    vertex can be left single together with at least one of the two. -/
theorem transfer (bound : cost S ≤ n) (p : Plain S) (b : TriangleFree S)
    (h : Double S x y) (a : Single S u) : Double S u x ∨ Double S u y := by
  induction n generalizing S x y u with
  | zero => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le a bound))
  | succ n ih =>
    by_cases e : u = x
    · subst u; exact .inr h
    by_cases f : u = y
    · subst u; exact .inl h.flip
    let A := minus (minus S x) y
    have sub : ∀ i, A i → S i := fun _ w => w.1.1
    have c : A u := ⟨⟨a.mem,e⟩,f⟩
    rcases peel (p.sub sub) (b.sub sub) c with r|⟨v,d,edge,r⟩
    · exact .inl (singleInRest h r)
    let B := minus (minus S u) v
    have s : ∀ i, minus S u i → S i := fun _ w => w.1
    have w : minus S u v :=
      ⟨sub _ d,fun eq => antiDiag u ((show v = u from eq) ▸ edge)⟩
    rcases peel (p.sub s) (b.sub s) w with l|⟨t,_,op,g⟩
    · have j : Double S u v := Nat.le_trans (Nat.succ_le_succ l) a
      exact False.elim (j.far edge)
    obtain ⟨j,z0⟩ := reduceTwo h edge r
    have m : cost (minus S u) ≤ cost B := Nat.le_of_succ_le_succ
      (Nat.le_trans a (addPair edge (fun _ hi d0 d1 => ⟨⟨hi,d0⟩,d1⟩)))
    have l : Single B t := Nat.le_trans g m
    have sub' : ∀ i, B i → S i := fun _ q => q.1.1
    have cap : cost B ≤ n := Nat.le_of_succ_le_succ (Nat.le_trans z0 bound)
    exact (ih cap (p.sub sub') (b.sub sub') j l).imp (shiftBack op a) (shiftBack op a)

theorem neighbor (p : Plain S) (b : TriangleFree S) (h : Double S x y)
    (a : Single S u) (e : Anti x u) : Double S u y :=
  (transfer (Nat.le_refl _) p b h a).resolve_left (fun q => q.far e.symm)

end SedenionPG32.CD.Ratio
