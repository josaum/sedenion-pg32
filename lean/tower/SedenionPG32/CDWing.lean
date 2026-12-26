import SedenionPG32.CDMeet

/- A pair on one side and two disjoint pairs on the other either
   leave two vertical classes and a clique, or force an obstruction
   that survives deletion of any independent set. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive

variable {l : Level} {P Q T U : V l → Prop} {x y a b w : V l}

theorem pairSize (d : x ≠ y) : Size {i // i = x ∨ i = y} 2 := by
  let f (i : {i // i = x ∨ i = y}) := if i.val = x then 0 else 1
  have eq (i : {i // i = x ∨ i = y}) (v : i.val ≠ x) : i.val = y := i.property.resolve_left v
  refine ⟨f,?_,?_,?_⟩
  · intro i; unfold f; split <;> decide
  · intro i j e; apply Subtype.ext; unfold f at e
    by_cases v : i.val = x
    · rw [ite_eq_left v] at e
      by_cases u : j.val = x
      · exact v.trans u.symm
      rw [ite_eq_right u] at e; cases e
    rw [ite_eq_right v] at e
    by_cases u : j.val = x
    · rw [ite_eq_left u] at e; cases e
    exact (eq i v).trans (eq j u).symm
  intro n h
  have a : n = 0 ∨ n = 1 := (by decide : ∀ i : Fin 2, i.val = 0 ∨ i.val = 1) ⟨n,h⟩
  rcases a with rfl|rfl
  · exact ⟨⟨x,Or.inl rfl⟩,ite_eq_left rfl⟩
  exact ⟨⟨y,Or.inr rfl⟩,ite_eq_right (Ne.symm d)⟩

theorem onlyPair [DecidablePred P] [DecidablePred Q] (h : Across P Q 3)
    (v : Bad Q x y) (q : ¬∃ i, required Q i ∧ i ≠ x ∧ i ≠ y) : Bridge P Q 3 := by
  let R := fun i => i = x ∨ i = y
  have d : DecidablePred R := fun _ => instDecidableOr
  have g : Compatible (Drop P R) := by
    intro i j u b c e f
    have : Decidable (Anti i j) := by unfold Anti; infer_instance
    by_cases s : Anti i j
    · exact s
    rcases meet h (a:=i) (b:=j) ⟨⟨u.1,c⟩,⟨b.1,e⟩,f,s⟩ v with l|l|l|l
    · exact False.elim (u.2 (.inl l))
    · exact False.elim (u.2 (.inr l))
    · exact False.elim (b.2 (.inl l))
    exact False.elim (b.2 (.inr l))
  have z0 : ¬Active (Drop Q R) := fun ⟨i,s,u⟩ =>
    q ⟨i,⟨s.1,u⟩,fun e => s.2 (.inl e),fun e => s.2 (.inr e)⟩
  refine ⟨R,d,2,1,0,pairSize v.2.2.1,cliqueFits g,?_,by decide⟩
  exact ⟨0,Nat.le_refl _,Fin 0,finSize _,fun _ _ => False,
    fun i => False.elim (Nat.not_lt_zero _ i.isLt),fun i s u => False.elim (z0 ⟨i,s,u⟩)⟩

theorem locked (h : Across P Q 3) (v : Bad Q x y) (e : Bad P x a) (f : Bad P y b)
    (ay : a ≠ y) (bx : b ≠ x) (ab : a ≠ b) (q : required Q w) (wx : w ≠ x) (wy : w ≠ y) :
    w ≠ a ∧ ¬Clash x w := by
  have na : w ≠ a := by
    intro r; subst w
    rcases meet h f (x:=x) (y:=a) ⟨v.1,q,e.2.2⟩ with t|t|t|t
    · exact v.2.2.1 t.symm
    · exact ay t.symm
    · exact bx t
    exact ab t.symm
  have nb : w ≠ b := by
    intro r; subst w
    rcases meet h e (x:=y) (y:=b) ⟨v.2.1,q,f.2.2⟩ with t|t|t|t
    · exact v.2.2.1 t
    · exact bx t.symm
    · exact ay t
    exact ab t
  refine ⟨na,fun g => ?_⟩
  rcases meet h f (x:=x) (y:=w) ⟨v.1,q,g⟩ with t|t|t|t
  · exact v.2.2.1 t.symm
  · exact wy t.symm
  · exact bx t
  exact nb t.symm

theorem survives (h : Across (Drop P T) (Drop Q U) 2) (r : AtMost P 2)
    (t : FreeList T) (u : FreeList U) (d : ∀ i, i ≠ z → T i → U i → False)
    (v : Bad Q x y) (e : Bad P x a) (f : Bad P y b)
    (ay : a ≠ y) (wx : w ≠ x) (wy : w ≠ y) (q : required Q w) (wa : w ≠ a) (g : ¬Clash x w)
    (ux : U x) [DecidablePred T] : False := by
  have xt : required (Drop P T) x := ⟨⟨e.1.1,fun s => d x e.1.2 s ux⟩,e.1.2⟩
  have wu : required (Drop Q U) w :=
    ⟨⟨q.1,fun s => g ⟨Ne.symm wx,u _ _ ux s (Ne.symm wx)⟩⟩,q.2⟩
  by_cases y0 : T y
  · have a0 : ¬T a := by
      intro s
      exact noThird r e f.1 v.2.2 ⟨ay,t _ _ s y0 ay⟩
    exact against h (x:=x) (y:=a) ⟨xt,⟨⟨e.2.1.1,a0⟩,e.2.1.2⟩,e.2.2⟩ wu
      (Ne.symm wx) (Ne.symm wa)
  exact against h (x:=x) (y:=y) ⟨xt,⟨⟨f.1.1,y0⟩,f.1.2⟩,v.2.2⟩ wu (Ne.symm wx) (Ne.symm wy)

theorem wings [DecidablePred P] [DecidablePred Q] [DecidablePred T] [DecidablePred U]
    (h : Across P Q 3) (r : AtMost P 2)
    (t : FreeList T) (u : FreeList U) (d : ∀ i, i ≠ z → T i → U i → False)
    (s : Across (Drop P T) (Drop Q U) 2)
    (v : Bad Q x y) (e : Bad P x a) (f : Bad P y b) (ay : a ≠ y) (bx : b ≠ x) :
    Bridge P Q 3 := by
  have ab : a ≠ b := by
    intro p; subst b
    exact noThird r e f.1 v.2.2 (flipC f.2.2)
  have b0 : ¬(T a ∧ T b) := by
    rintro ⟨c,g⟩
    have p : Bad P a b := ⟨e.2.1,f.2.1,ab,t _ _ c g ab⟩
    rcases meet h p v with l|l|l|l
    · exact e.2.2.1 l.symm
    · exact ay l
    · exact bx l
    exact f.2.2.1 l.symm
  have dec : Decidable (∃ i, required Q i ∧ i ≠ x ∧ i ≠ y) := by
    unfold required; infer_instance
  cases dec with
  | isFalse g => exact onlyPair h v g
  | isTrue g =>
    obtain ⟨w,q,wx,wy⟩ := g
    exfalso
    by_cases ux : U x
    · have p := locked h v e f ay bx ab q wx wy
      exact survives s r t u d v e f ay wx wy q p.1 p.2 ux
    by_cases uy : U y
    · have p := locked h (flipB v) f e bx ay (Ne.symm ab) q wy wx
      exact survives s r t u d (flipB v) f e bx wy wx q p.1 p.2 uy
    have pair : Bad (Drop Q U) x y :=
      ⟨⟨⟨v.1.1,ux⟩,v.1.2⟩,⟨⟨v.2.1.1,uy⟩,v.2.1.2⟩,v.2.2⟩
    by_cases ta : T a
    · exact against (reverse s) pair (a:=b)
        ⟨⟨f.2.1.1,fun tb => b0 ⟨ta,tb⟩⟩,f.2.1.2⟩ (Ne.symm bx) f.2.2.1
    exact against (reverse s) pair (a:=a) ⟨⟨e.2.1.1,ta⟩,e.2.1.2⟩ e.2.2.1 (Ne.symm ay)

end SedenionPG32.CD.Ratio
