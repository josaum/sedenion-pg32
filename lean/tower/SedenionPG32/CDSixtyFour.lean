import SedenionPG32.CDRobust

/- The remaining numerical case in dimension 64 is a packing of five.
   The comparison is for all decidable demands, including the scalar. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive
variable {l : Level} {P Q T I : V l → Prop}

theorem twoKept [DecidablePred I] (h : AtMost (Drop Q I) 1) (a : Packed Q 3) :
    Packed (fun i => Q i ∧ I i) 2 := by
  obtain ⟨x,u,d,t⟩ := (more _ _).mp a
  obtain ⟨y,v,e,s⟩ := (more _ _).mp t
  obtain ⟨w,b,f,_⟩ := (more _ _).mp s
  have keepTwo {i j} (pi : required Q i) (pj : required Q j) (k : Clash i j) :
      (I i ∨ I j) ∧ (I i → I j → Packed (fun i => Q i ∧ I i) 2) := by
    refine ⟨?_,fun x y => byPair (x:=i) (y:=j)
      ⟨⟨⟨pi.1,x⟩,pi.2⟩,⟨⟨pj.1,y⟩,pj.2⟩,k⟩⟩
    by_cases r : I i ∨ I j
    · exact r
    have g := h _ (byPair (x:=i) (y:=j)
      ⟨⟨⟨pi.1,fun z0 => r (.inl z0)⟩,pi.2⟩,⟨⟨pj.1,fun z0 => r (.inr z0)⟩,pj.2⟩,k⟩)
    exact False.elim (Nat.not_le_of_gt (by decide : 1 < 2) g)
  have c := keepTwo (i:=x) (j:=y) ⟨u,d⟩ ⟨v.1,e⟩ v.2
  have r := keepTwo (i:=x) (j:=w) ⟨u,d⟩ ⟨b.1.1,f⟩ b.1.2
  have z0 := keepTwo (i:=y) (j:=w) ⟨v.1,e⟩ ⟨b.1.1,f⟩ b.2
  rcases c.1 with j|j
  · exact z0.1.elim (c.2 j) (r.2 j)
  exact r.1.elim (fun i => c.2 i j) (z0.2 j)

theorem threeKept [DecidablePred I] [DecidablePred Q] (d : FreeList I)
    (q : ∀ i, I i → i ≠ z) (h : AtMost (Drop Q I) 1) (a : Packed Q 3) :
    ∃ (T : V l → Prop) (_ : DecidablePred T) (n : Nat),
      Listed T Q n ∧ 3 ≤ n ∧ AtMost (Drop Q T) 1 := by
  obtain ⟨J,g,t⟩ := asSet a
  have test : Decidable (∃ i, Q i ∧ I i ∧ ¬J i) := by infer_instance
  cases test with
  | isFalse u =>
    exact ⟨J,g,3,t,Nat.le_refl _,fun m p =>
      h m (packedSub (fun i v => ⟨v.1,fun y => u ⟨i,v.1,y,v.2⟩⟩) p)⟩
  | isTrue u =>
    obtain ⟨x,c,e,v⟩ := u
    have z0 : AtMost (Drop J I) 1 :=
      fun m b => h _ (packedSub (fun i w => ⟨(t.2.2 i w.1).1,w.2⟩) b)
    have r := twoKept z0 (onSet t.1 t.2.1 (fun i w => ⟨w,(t.2.2 i w).2⟩))
    let T := fun i => Q i ∧ I i
    have dec : DecidablePred T := by intro i; unfold T; infer_instance
    have p : Packed T 3 := by
      apply (more _ _).mpr
      refine ⟨x,⟨c,e⟩,q x e,packedSub ?_ r⟩
      intro i k
      have ne : x ≠ i := fun a0 => v (a0.symm ▸ k.1)
      exact ⟨⟨(t.2.2 i k.1).1,k.2⟩,ne,d x i e k.2 ne⟩
    have f : 3 ≤ setSize T := weak p
      ⟨{i // T i},hasSize T,fun i j => i.val = j,fun i => Real.sufficient _
        (fun _ _ r1 r2 _ _ ne => False.elim (ne (r1.symm.trans r2))),
        fun i w _ => ⟨⟨i,w⟩,rfl⟩⟩
    exact ⟨T,dec,_,⟨hasSize _,fun _ _ j k => d _ _ j.2 k.2,fun i y =>
      ⟨y.1,q _ y.2⟩⟩,f,fun m b =>
      h m (packedSub (fun _ w => ⟨w.1,fun y => w.2 ⟨w.1,y⟩⟩) b)⟩

theorem highSide {P Q : V (stage 2) → Prop} [DecidablePred P] [DecidablePred Q]
    (h : Across P Q 5) (a : Packed P 4) (b : Packed Q 3) : Bridge P Q 6 := by
  obtain ⟨I,d,v⟩ := asSet a
  have g : AtMost (Drop Q I) 1 := residual h v (by decide)
  obtain ⟨T,e,n,t,q,w⟩ := threeKept v.2.1 (fun i u => (v.2.2 i u).2) g b
  have l : n ≤ 5 := capLeft (reverse h) _ (onSet t.1 t.2.1 t.2.2)
  obtain ⟨x,r⟩ := Nat.le.dest l
  have le : x ≤ 2 := cutLeft (x:=3) (Nat.le_trans (Nat.add_le_add_right q x) (Nat.le_of_eq r))
  have s := low 2 (Drop P T) x (Nat.le_trans le (by decide))
    (residual (reverse h) t (Nat.le_of_eq r.symm))
  refine ⟨T,e,n,x,1,t.1,?_,oneFits w,?_⟩
  · unfold price at s; rw [ite_eq_left le] at s; exact s
  rw [Nat.add_comm (x+1) n,← Nat.add_assoc,r]; exact Nat.le_refl _

theorem fourOrLess (S : V (stage 2) → Prop) [DecidablePred S] :
    Packed S 4 ∨ AtMost S 3 := by
  cases packedDecision 4 S with
  | isTrue t => exact .inl t
  | isFalse t => exact .inr (fun n r =>
      Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (weak r (show Covered S 4 from bands 2 S))
        (fun e => t (by rw [e] at r; exact r))))

theorem belowOrThree (S : V (stage 2) → Prop) [DecidablePred S] :
    Fits S 2 ∨ Packed S 3 := by
  rcases fourOrLess S with t|t
  · obtain ⟨_,_,_,p⟩ := (more _ _).mp t
    exact .inr (packedSub (fun _ h => h.1) p)
  cases packedDecision 3 S with
  | isTrue g => exact .inr g
  | isFalse g => exact .inl (low 2 S 2 (by decide) (fun n p =>
      Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (t _ p) (fun e => g (by rw [e] at p; exact p)))))

theorem budgetFive {P Q : V (stage 2) → Prop} [DecidablePred P] [DecidablePred Q]
    (h : Across P Q 5) : Bridge P Q 6 := by
  rcases belowOrThree P with p|p
  · exact separate p (show Fits Q 4 from ⟨4,Nat.le_refl _,bands 2 _⟩) (by decide)
  rcases belowOrThree Q with q|q
  · exact separate (show Fits P 4 from ⟨4,Nat.le_refl _,bands 2 _⟩) q (by decide)
  rcases fourOrLess P with a|a
  · exact highSide h a q
  rcases fourOrLess Q with b|b
  · exact swap (highSide (reverse h) b p)
  obtain ⟨I,d,i⟩ := asSet p
  obtain ⟨J,e,j⟩ := asSet q
  exact separate (robust32 a j.2.1 (residual (reverse h) j (by decide)))
    (robust32 b i.2.1 (residual h i (by decide))) (by decide)

theorem sixtyFour {S : V (stage 3) → Prop} [DecidablePred S] {n m : Nat}
    (t : Minimum S n) (a : Maximum S m) : 3*n ≤ 4*m := by
  cases Nat.lt_or_ge m 5 with
  | inl l => exact smallRatio t a (Nat.le_of_lt_succ l)
  | inr g =>
    by_cases e : m = 5
    · subst m
      obtain ⟨x,b,c⟩ := fromBridge (k:=2) (by decide) (budgetFive (coupled (k:=2) a.2))
      exact Nat.le_trans (Nat.mul_le_mul_left 3 (Nat.le_trans (t.2 _ c) b)) (by decide)
    have d : 6 ≤ m := Nat.lt_of_le_of_ne g (Ne.symm e)
    exact Nat.le_trans (Nat.mul_le_mul_left 3 (t.2 8 (bands 3 _))) (Nat.mul_le_mul_left 4 d)

end SedenionPG32.CD.Ratio
