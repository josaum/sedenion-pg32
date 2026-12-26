import SedenionPG32.CDLowRatio

/- If two projected incompatible pairs miss each other they lift to
   four points. This gives an intersection rule in a packing of rank three. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive

variable {l : Level} {P Q R U : V l → Prop} {x y z' a b : V l}

def Clash (i j : V l) := i ≠ j ∧ ¬ Anti i j
def Bad (P : V l → Prop) (i j : V l) := required P i ∧ required P j ∧ Clash i j
def alone (x : V l) (i : V l) := i = x
def minus (P : V l → Prop) (x : V l) := Drop P (alone x)
instance aloneDec (x : V l) : DecidablePred (alone x) := fun _ => decEq _ _
instance minusDec (P : V l → Prop) [DecidablePred P] (x : V l) :
    DecidablePred (minus P x) := dropDec _ _
instance badDec (P : V l → Prop) [DecidablePred P] (x y : V l) : Decidable (Bad P x y) := by
  unfold Bad Clash required Anti; infer_instance

theorem flipC (d : Clash x y) : Clash y x := ⟨Ne.symm d.1,fun e => d.2 e.symm⟩
theorem flipB (d : Bad P x y) : Bad P y x := ⟨d.2.1,d.1,flipC d.2.2⟩

theorem byPair (e : Bad P x y) : Packed P 2 :=
  (more _ _).mpr ⟨x,e.1.1,e.1.2,(more _ _).mpr
    ⟨y,⟨e.2.1.1,e.2.2⟩,e.2.1.2,vac _⟩⟩

theorem edgeOr (P : V l → Prop) [DecidablePred P] : Compatible P ∨ ∃ i j, Bad P i j := by
  have s : Decidable (∃ i j, Bad P i j) := by infer_instance
  cases s with
  | isTrue e => exact .inr e
  | isFalse e =>
    left
    intro i j u v a b d
    have : Decidable (Anti i j) := by unfold Anti; infer_instance
    by_cases h : Anti i j
    · exact h
    exact False.elim (e ⟨i,j,⟨u,a⟩,⟨v,b⟩,d,h⟩)

theorem cliqueFits [DecidablePred P] (h : Compatible P) : Fits P 1 :=
  ⟨1,Nat.le_refl _,Fin 1,finSize _,fun _ => P,fun _ => Real.sufficient _ h,fun _ u _ => ⟨fz,u⟩⟩

theorem noThird (h : AtMost P 2) (e : Bad P x y) (g : required P a)
    (u : Clash x a) (v : Clash y a) : False :=
  Nat.not_le_of_gt (by decide : 2 < 3) (h 3 ((more _ _).mpr ⟨x,e.1.1,e.1.2,
    byPair (x:=y) (y:=a)
      ⟨⟨⟨e.2.1.1,e.2.2⟩,e.2.1.2⟩,⟨⟨g.1,u⟩,g.2⟩,v⟩⟩))

theorem meet (h : Across P Q 3) (u : Bad P a b) (v : Bad Q x y) :
    a = x ∨ a = y ∨ b = x ∨ b = y := by
  by_cases e : a = x ∨ a = y ∨ b = x ∨ b = y
  · exact e
  let A0 := fun i => i = a ∨ i = b
  let B0 := fun i => i = x ∨ i = y
  have d : ∀ i, i ≠ z → A0 i → B0 i → False := by
    intro i _ r t; apply e
    rcases r with r|r <;> subst i
    · exact t.imp_right (fun g => .inl g)
    exact .inr (.inr t)
  exact False.elim (Nat.not_le_of_gt (by decide : 3 < 2+2)
    (h A0 B0 2 2 (by rintro _ (rfl|rfl); exact u.1.1; exact u.2.1.1)
      (by rintro _ (rfl|rfl); exact v.1.1; exact v.2.1.1) d
      (byPair (x:=a) (y:=b) ⟨⟨.inl rfl,u.1.2⟩,⟨.inr rfl,u.2.1.2⟩,u.2.2⟩)
      (byPair (x:=x) (y:=y) ⟨⟨.inl rfl,v.1.2⟩,⟨.inr rfl,v.2.1.2⟩,v.2.2⟩)))

theorem forced (h : Across P Q 3) (v : Bad Q x y) (e : Bad (minus P y) a b) :
    ∃ w, Bad P x w ∧ w ≠ y := by
  have u : Bad P a b := ⟨⟨e.1.1.1,e.1.2⟩,⟨e.2.1.1.1,e.2.1.2⟩,e.2.2⟩
  rcases meet h u v with r|r|r|r
  · subst a; exact ⟨b,u,e.2.1.1.2⟩
  · exact False.elim (e.1.1.2 r)
  · subst b; exact ⟨a,flipB u,e.1.1.2⟩
  exact False.elim (e.2.1.1.2 r)

theorem avoid (h : Across P Q 3) (v : Bad Q x y) [DecidablePred P] :
    Compatible (minus P y) ∨ ∃ w, Bad P x w ∧ w ≠ y := by
  rcases edgeOr (minus P y) with g|⟨u,w,e⟩
  · exact .inl g
  exact .inr (forced h v e)

theorem against (h : Across P Q 2) (e : Bad P x y) (u : required Q a)
    (d : x ≠ a) (f : y ≠ a) : False := by
  have r : Packed (minus P a) 2 := byPair (x:=x) (y:=y)
    ⟨⟨⟨e.1.1,d⟩,e.1.2⟩,⟨⟨e.2.1.1,f⟩,e.2.1.2⟩,e.2.2⟩
  have g := h (minus P a) (alone a) 2 1 (fun _ v => v.1)
    (fun _ e => (show _ = a from e).symm ▸ u.1) (fun _ _ v w => v.2 w)
    r ((more _ _).mpr ⟨a,rfl,u.2,vac _⟩)
  exact Nat.not_le_of_gt (by decide : 2 < 2+1) g

theorem hub (x : V l) [DecidablePred P] [DecidablePred Q]
    (a : Compatible (minus P x)) (b : Compatible (minus Q x)) :
    Bridge P Q 3 := by
  have s : Size {i // alone x i} 1 := by
    refine ⟨fun _ => 0,fun _ => Nat.zero_lt_succ _,?_,?_⟩
    · exact fun i j _ => Subtype.ext ((show i.val = x from i.property).trans (Eq.symm j.property))
    exact fun i e => ⟨⟨x,rfl⟩,(Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ e)).symm⟩
  exact ⟨alone x,aloneDec _,1,1,1,s,cliqueFits a,cliqueFits b,by decide⟩

end SedenionPG32.CD.Ratio
