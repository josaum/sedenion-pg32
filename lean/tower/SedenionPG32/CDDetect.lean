import SedenionPG32.CDLayers

/- The two neighbors of a critical vertex leave at most two vertices
   beyond their joint neighborhood. The two-step bound forces a seven-cycle. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive Passes

variable {k n m : Nat} {S : V (stage k) → Prop} [DecidablePred S]

variable {x y : V (stage k)}

theorem otherNeighbor (h : TwoRows k S) (c : Core S) (p : S x) (q : S y) (d : x ≠ y) :
    ∃ t, S t ∧ t ≠ x ∧ Anti y t := by
  have a : minus S x y := ⟨q,Ne.symm d⟩
  have ht := twoRowsSub h (T:=minus S x) (fun _ v => v.1)
  rcases peel (twoRowsPlain ht) (twoRowsGraph ht) a with u|⟨t,v,r,_⟩
  · exact False.elim (c.2.1 x y (Nat.le_trans (Nat.succ_le_succ u) (c.1 x p)))
  exact ⟨t,v.1,v.2,r⟩

theorem pairRemainder (h : TwoRows k S) (a : Maximum S 3) (p : S x) (q : S y)
    (d : x ≠ y) (f : ¬Anti x y) : setSize (keep (keep S x) y) ≤ 2 := by
  have b := twoRowsPlain h
  have t : AtMost (keep (keep S x) y) 1 := by
    intro r u
    have w : Packed S (r+2) := (more _ _).mpr ⟨x,p,b _ p,
      (more _ _).mpr ⟨y,⟨q,d,f⟩,b _ q,u⟩⟩
    exact Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (a.2 _ w))
  obtain ⟨m,g⟩ := peak t
  have l := twoRowsDensity (twoRowsSub h (fun _ u => u.1.1)) g
  apply Nat.le_of_not_lt
  intro e
  have j : 11*3 ≤ 28*1 := Nat.le_trans (Nat.mul_le_mul_left 11 e)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans l (Nat.mul_le_mul_left 28 (t _ g.1))))
  exact (by decide : ¬11*3 ≤ 28*1) j

theorem coreSeven (h : TwoRows k S) (c : Core S) (size : setSize S = 7) (a : Maximum S 3) :
    SevenCycle S := by
  apply walkInduced (twoRowsFive h)
  apply Decidable.byContradiction
  intro w
  obtain ⟨f,u,g⟩ := a.1
  have d := (g ⟨0,by decide⟩ ⟨1,by decide⟩ (by decide)).1
  have p := (u ⟨1,by decide⟩).1
  obtain ⟨i,b,_,l⟩ := otherNeighbor h c (u ⟨0,by decide⟩).1 p d
  obtain ⟨j,e,v,r⟩ := otherNeighbor h c b p (fun t => antiDiag _ (t ▸ l))
  have t := pairRemainder h a b e (Ne.symm v)
    (fun z0 => twoRowsGraph h _ _ _ p b e l r z0)
  have l2 := smallLayer h size a w p
  let D := Drop S (layer2 S (f ⟨1,by decide⟩))
  have split : setSize S ≤ setSize (layer2 S (f ⟨1,by decide⟩)) + setSize D := by
    apply countSplit
    intro x y
    by_cases z0 : layer2 S (f ⟨1,by decide⟩) x
    · exact .inl z0
    exact .inr ⟨y,z0⟩
  have rest : setSize D ≤ setSize (fun x => x=i ∨ x=j) + setSize (keep (keep S i) j) := by
    apply countSplit
    intro x y
    by_cases t0 : x=i ∨ x=j
    · exact .inl t0
    exact .inr ⟨⟨y.1,fun q => t0 (.inl q.symm),fun q => y.2 ⟨y.1,i,b,l,q⟩⟩,
      fun q => t0 (.inr q.symm),fun q => y.2 ⟨y.1,j,e,r,q⟩⟩
  have two : setSize (fun x => x=i ∨ x=j) ≤ 2 :=
    Adaptive.compare (hasSize _) (pairSize (Ne.symm v)) (fun x => x) (fun _ _ t0 => t0)
  have bad := Nat.le_trans split (Nat.add_le_add l2 (Nat.le_trans rest (Nat.add_le_add two t)))
  rw [size] at bad
  exact (by decide : ¬7 ≤ 2+(2+2)) bad

theorem criticalWitness (h : TwoRows k S) (c : Core S) (a : Maximum S m)
    (f : 13*m < 10*cost S) :
    m = 3 ∧ cost S = 4 ∧ setSize S = 7 ∧ SevenCycle S := by
  obtain ⟨r,t,u⟩ := narrowCore h c a f
  subst m
  exact ⟨rfl,t,u,coreSeven h c u a⟩

theorem stability (h : TwoRows k S) (g : ¬SevenCycle S) (t : Minimum S n) (a : Maximum S m) :
    10*n ≤ 13*m := by
  apply coreBound (twoRowsPlain h) (twoRowsGraph h) _ t a
  intro T _ e c
  obtain ⟨v,b⟩ := peak (S:=T) (p:=cost T) (fun _ q => weak q (leastCost T).1)
  exact ⟨v,b.1,Nat.le_of_not_lt (fun f =>
    g (liftSeven e (criticalWitness (twoRowsSub h e) c b f).2.2.2))⟩

theorem detection (h : TwoRows k S) (t : Minimum S n) (a : Maximum S m)
    (d : 13*m < 10*n) : SevenCycle S := by
  by_cases w : WalkSeven S
  · exact walkInduced (twoRowsFive h) w
  have s : ¬SevenCycle S := by
    rintro ⟨f,u,_,r⟩
    exact w ⟨f ⟨0,by decide⟩,f ⟨1,by decide⟩,f ⟨2,by decide⟩,f ⟨3,by decide⟩,f ⟨4,by decide⟩,f ⟨5,by decide⟩,f ⟨6,by decide⟩,u _,u _,u _,u _,u _,u _,u _,
      (r ⟨0,by decide⟩ ⟨1,by decide⟩).mpr (by decide),(r ⟨1,by decide⟩ ⟨2,by decide⟩).mpr (by decide),(r ⟨2,by decide⟩ ⟨3,by decide⟩).mpr (by decide),
      (r ⟨3,by decide⟩ ⟨4,by decide⟩).mpr (by decide),(r ⟨4,by decide⟩ ⟨5,by decide⟩).mpr (by decide),(r ⟨5,by decide⟩ ⟨6,by decide⟩).mpr (by decide),
      (r ⟨6,by decide⟩ ⟨0,by decide⟩).mpr (by decide)⟩
  exact False.elim (Nat.not_le_of_gt d (stability h s t a))

end SedenionPG32.CD.Ratio
