import SedenionPG32.CDBridge

/- Small independence numbers. The budget is written without division
   and used only for arguments at most four. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive

variable {l : Level} {k p m n : Nat}

def price (p : Nat) := if p ≤ 2 then p else p+1

def Low (k : Nat) := ∀ (S : V (stage k) → Prop) [DecidablePred S] (n : Nat),
  n ≤ 4 → AtMost S n → Fits S (price n)

theorem weaken {P : V l → Prop} (x : Fits P m) (e : m ≤ n) : Fits P n := by
  obtain ⟨t,a,b⟩ := x
  exact ⟨t,Nat.le_trans a e,b⟩

theorem zeroFits {P : V l → Prop} [DecidablePred P] (h : AtMost P 0) : Fits P 0 := by
  have a : ¬Active P := fun u => Nat.not_le_of_gt (bitPos u) (h _ (packOne P))
  exact ⟨_,h _ (packOne P),coverOne P (fun i _ b _ d => False.elim (a ⟨i,b,d⟩))⟩

theorem oneFits {P : V l → Prop} [DecidablePred P] (h : AtMost P 1) : Fits P 1 := by
  have a : Compatible P := by
    intro i j u v x y d
    have : Decidable (Anti i j) := by unfold Anti; infer_instance
    by_cases t : Anti i j
    · exact t
    have two : Packed P 2 :=
      (more P 1).mpr ⟨i,u,x,(more _ 0).mpr ⟨j,⟨v,d,t⟩,y,vac _⟩⟩
    exact False.elim (Nat.not_le_of_gt (by decide : 1 < 2) (h 2 two))
  exact ⟨_,h _ (packOne P),coverOne P a⟩

theorem oneOrTwo (Q : V l → Prop) [DecidablePred Q] :
    Fits Q 1 ∨ Packed Q 2 := by
  cases packedDecision 2 Q with
  | isTrue h => exact .inr h
  | isFalse bad =>
    left
    have c : Compatible Q := by
      intro i j u v x y d
      have : Decidable (Anti i j) := by unfold Anti; infer_instance
      by_cases t : Anti i j
      · exact t
      exact False.elim (bad ((more _ _).mpr
        ⟨i,u,x,(more _ _).mpr ⟨j,⟨v,d,t⟩,y,vac _⟩⟩))
    exact ⟨_,by unfold GL.bit; split <;> decide,coverOne Q c⟩

theorem pricePlus (m n : Nat) : price n + 0 + m ≤ price (m+n) := by
  unfold price
  rw [Nat.add_zero]
  by_cases a : n ≤ 2
  · rw [ite_eq_left a,Nat.add_comm n m]; split
    · exact Nat.le_refl _
    exact Nat.le_succ _
  have b : ¬m+n ≤ 2 := fun d => a (Nat.le_trans (Nat.le_add_left _ _) d)
  rw [ite_eq_right a,ite_eq_right b,Nat.add_comm (n+1) m,Nat.add_assoc]
  exact Nat.le_refl _

theorem full (ih : Low k) {P Q : V (stage k) → Prop} [DecidablePred P] [DecidablePred Q]
    (h : Across P Q p) (w : p ≤ 4) (a : Packed P p) : Bridge P Q (price p) := by
  obtain ⟨I,d,t⟩ := asSet a
  have b : AtMost (Drop Q I) 0 := residual h t (Nat.le_refl p)
  let T := fun i => Q i ∧ I i
  have inst : DecidablePred T := by intro i; unfold T; infer_instance
  have g : Listed T Q (setSize T) :=
    ⟨hasSize _,fun i j x y => t.2.1 _ _ x.2 y.2,fun i x => ⟨x.1,(t.2.2 i x.2).2⟩⟩
  have q : setSize T ≤ p := Adaptive.compare g.1 t.1
    (fun i => ⟨i.val,i.property.2⟩) (fun _ _ e => Subtype.ext (congrArg (fun w : {i // I i} => w.val) e))
  obtain ⟨v,e⟩ := Nat.le.dest q
  have l : v ≤ 4 := Nat.le_trans (Nat.le_add_left v (setSize T))
      (Nat.le_trans (Nat.le_of_eq e) w)
  refine ⟨T,inst,setSize T,price v,0,g.1,ih _ _ l (residual (reverse h) g (Nat.le_of_eq e.symm)),
    shrink (zeroFits b) (fun _ x => ⟨x.1,fun y => x.2 ⟨x.1,y⟩⟩),?_⟩
  rw [← e]
  exact pricePlus _ _

theorem few {T : V l → Prop} (s : Size {x // T x} n) (l0 : n < 2)
    {i j} (a : T i) (b : T j) : i = j := by
  obtain ⟨f,g⟩ := s
  have q (x) : f x = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (g.lt x) (Nat.le_of_lt_succ l0)))
  exact congrArg Subtype.val (g.inj ⟨i,a⟩ ⟨j,b⟩ ((q _).trans (q _).symm))

theorem augment {Q U : V l → Prop} [DecidablePred U]
    (g : Listed U Q n) (b : AtMost (Drop Q U) 1) (a : Packed Q 2) :
    ∃ (T : V l → Prop) (_ : DecidablePred T) (r : Nat),
      Listed T Q r ∧ 2 ≤ r ∧ AtMost (Drop Q T) 1 := by
  cases Nat.lt_or_ge n 2 with
  | inr e => exact ⟨U,by assumption,n,g,e,b⟩
  | inl e =>
    obtain ⟨T,d,t⟩ := asSet a
    have sub (i) (x : U i) : T i := by
      by_cases u : T i
      · exact u
      have z0 : Packed (Drop Q U) 2 := onSet t.1 t.2.1 (fun j y =>
        ⟨⟨(t.2.2 _ y).1,fun w => u (by rw [few g.1 e x w]; exact y)⟩,(t.2.2 _ y).2⟩)
      exact False.elim (Nat.not_le_of_gt (by decide : 1 < 2) (b _ z0))
    exact ⟨T,d,2,t,Nat.le_refl _,fun m f =>
      b m (packedSub (fun i v => ⟨v.1,fun w => v.2 (sub i w)⟩) f)⟩

theorem threeFour (ih : Low k) {P Q : V (stage k) → Prop} [DecidablePred P] [DecidablePred Q]
    (h : Across P Q 4) (a : Maximum P 3) : Bridge P Q 5 := by
  rcases oneOrTwo Q with b|b
  · exact separate (ih P 3 (by decide) a.2) b (by decide)
  obtain ⟨I,d,t⟩ := asSet a.1
  have q : AtMost (Drop Q I) 1 := residual h t (by decide)
  let U := fun i => Q i ∧ I i
  have inst : DecidablePred U := by intro i; unfold U; infer_instance
  have g : Listed U Q (setSize U) :=
    ⟨hasSize _,fun i j x y => t.2.1 _ _ x.2 y.2,fun i x => ⟨x.1,(t.2.2 i x.2).2⟩⟩
  have u : AtMost (Drop Q U) 1 :=
    fun m f => q m (packedSub (fun _ v => ⟨v.1,fun w => v.2 ⟨v.1,w⟩⟩) f)
  obtain ⟨T,f,r,c,lo0,w⟩ := augment g u b
  have r0 : r ≤ 4 := by
    have z0 := (reverse h) T (fun _ => False) r 0 (fun i y => (c.2.2 i y).1)
      (fun _ y => False.elim y) (fun _ _ _ y => y)
      (onSet c.1 c.2.1 (fun i y => ⟨y,(c.2.2 i y).2⟩)) (vac _)
    exact z0
  obtain ⟨v,e⟩ := Nat.le.dest r0
  have le : v ≤ 2 := cutLeft (x:=2) (Nat.le_trans (Nat.add_le_add_right lo0 v) (Nat.le_of_eq e))
  refine ⟨T,f,r,price v,1,c.1,ih _ _ (Nat.le_trans le (by decide))
    (residual (reverse h) c (Nat.le_of_eq e.symm)),oneFits w,?_⟩
  unfold price; rw [ite_eq_left le,Nat.add_comm (v+1) r,← Nat.add_assoc,e]
  exact Nat.le_refl _

end SedenionPG32.CD.Ratio
