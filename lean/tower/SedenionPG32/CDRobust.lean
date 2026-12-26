import SedenionPG32.CDWing

/- In rank three, a drop in rank after removing an independent set
   forces a three-class cover on two sides of packing number at most two. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive

variable {l : Level} {P Q T U : V l → Prop} {x y a b : V l}

theorem star [DecidablePred P] [DecidablePred Q] [DecidablePred T] [DecidablePred U]
    (h : Across P Q 3) (p : AtMost P 2) (q : AtMost Q 2)
    (t : FreeList T) (u : FreeList U) (d : ∀ i, i ≠ z → T i → U i → False)
    (s : Across (Drop P T) (Drop Q U) 2)
    (e : Bad P a b) (c : Compatible (minus P x)) : Bridge P Q 3 := by
  rcases edgeOr (minus Q x) with g|⟨i,j,r⟩
  · exact hub x c g
  have c0 (v w) (e0 : Bad P v w) : v = x ∨ w = x := by
    by_cases k : v = x
    · exact .inl k
    by_cases j0 : w = x
    · exact .inr j0
    exact False.elim (e0.2.2.2 (c _ _ ⟨e0.1.1,k⟩ ⟨e0.2.1.1,j0⟩ e0.1.2 e0.2.1.2 e0.2.2.1))
  have f : ∃ y, Bad P x y := by
    rcases c0 _ _ e with l|l
    · subst a; exact ⟨_,e⟩
    subst b; exact ⟨_,flipB e⟩
  obtain ⟨y,v⟩ := f
  obtain ⟨w,o,wx⟩ := forced (reverse h) (flipB v) r
  rcases avoid (reverse h) v with g|⟨z0,a0,zy⟩
  · apply hub y _ g
    rcases edgeOr (minus P y) with k0|⟨c1,c2,g0⟩
    · exact k0
    exfalso
    have f0 : Bad P c1 c2 :=
      ⟨⟨g0.1.1.1,g0.1.2⟩,⟨g0.2.1.1.1,g0.2.1.2⟩,g0.2.2⟩
    have t0 : ∃ i, Bad P x i ∧ i ≠ y := by
      rcases c0 _ _ f0 with z0|z0
      · subst c1; exact ⟨_,f0,g0.2.1.1.2⟩
      subst c2; exact ⟨_,flipB f0,g0.1.1.2⟩
    obtain ⟨i0,j0,iy⟩ := t0
    rcases meet h j0 o with v0|v0|v0|v0
    · exact v.2.2.1 v0
    · exact wx v0.symm
    · exact iy v0
    subst i0; exact noThird p v j0.2.1 j0.2.2 o.2.2
  exact swap (wings (reverse h) q u t (fun _ n v1 v2 => d _ n v2 v1)
    (reverse s) v a0 o zy wx)

theorem twoLayers [DecidablePred P] [DecidablePred Q] [DecidablePred T] [DecidablePred U]
    (h : Across P Q 3) (p : AtMost P 2) (q : AtMost Q 2)
    (t : FreeList T) (u : FreeList U) (d : ∀ i, i ≠ z → T i → U i → False)
    (s : Across (Drop P T) (Drop Q U) 2)
    (cp : Fits P 2) (cq : Fits Q 2) : Bridge P Q 3 := by
  rcases edgeOr P with c|⟨a,b,e⟩
  · exact separate (cliqueFits c) cq (by decide)
  rcases edgeOr Q with c|⟨x,y,v⟩
  · exact separate cp (cliqueFits c) (by decide)
  rcases avoid h v with g|⟨i,a0,iy⟩
  · exact star h p q t u d s e g
  rcases avoid h (flipB v) with g|⟨j,b0,jx⟩
  · exact star h p q t u d s e g
  exact wings h p t u d s v a0 b0 iy jx

theorem robust32 {S D : V (stage 2) → Prop} [DecidablePred S] [DecidablePred D]
    (a : AtMost S 3) (t : FreeList D) (q : AtMost (Drop S D) 2) : Fits S 3 := by
  let T := fun i : V (stage 1) => D (lo i) ∧ i ≠ z
  let U := fun i : V (stage 1) => D (hi i) ∧ i ≠ z
  have d : DecidablePred T := by intro i; unfold T; infer_instance
  have g : DecidablePred U := by intro i; unfold U; infer_instance
  have e0 : FreeList T := fun i j hi hj ne b => t _ _ hi.1 hj.1
    (fun r => ne (lo.inj r)) (anti_lift.mpr b)
  have e1 : FreeList U := fun i j hi hj ne b => t _ _ hi.1 hj.1
    (fun r => ne (V.hi.inj r)) ((Sparse.upperAnti hi.2 hj.2).mpr b)
  have e : ∀ i, i ≠ z → T i → U i → False := fun i n u v =>
    t _ _ u.1 v.1 (by intro x; cases x) ((mixed_rigidity n n).mpr rfl)
  have x : Across (Drop (left S) T) (Drop (right S) U) 2 := by
    intro R W m n r w c p0 q0
    let X := fun i => R i ∧ i ≠ z
    let Y := fun i => W i ∧ i ≠ z
    have aux {L : V (stage 1) → Prop} {v0} (p1 : Packed L v0) :
        Packed (fun i => L i ∧ i ≠ z) v0 := by
      obtain ⟨f,b,c0⟩ := p1
      exact ⟨f,fun i => ⟨b i,(b i).2⟩,c0⟩
    exact coupled (k:=1) q X Y m n
      (fun i h => ⟨(r i h.1).1,fun s => (r i h.1).2 ⟨s,h.2⟩⟩)
      (fun i h => ⟨(w i h.1).1,fun s => (w i h.1).2 ⟨s,h.2⟩⟩)
      (fun i n0 s z0 => c i n0 s.1 z0.1) (aux p0) (aux q0)
  have c0 : Covered (left S) 2 := bands 1 _
  have c1 : Covered (right S) 2 := bands 1 _
  exact fromBridge (k:=1) (by decide) (twoLayers (coupled (k:=1) a)
    (fun _ p => weak p c0) (fun _ p => weak p c1) e0 e1 e x
    ⟨2,Nat.le_refl _,c0⟩ ⟨2,Nat.le_refl _,c1⟩)

end SedenionPG32.CD.Ratio
