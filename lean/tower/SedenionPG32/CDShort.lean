import SedenionPG32.CDTransfer

/- When a triangle-free optimum costs more than half the vertices, one
   singleton is unavoidable. Two forced singletons induce a separation. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive

variable {l : Level} {P Q : V l → Prop} [DecidablePred P] [DecidablePred Q]
  {k n : Nat} {S : V (stage k) → Prop} [DecidablePred S]

theorem countSub (h : ∀ i, Q i → P i) : setSize Q ≤ setSize P :=
  Adaptive.compare (hasSize Q) (hasSize P) (fun i => ⟨i.val,h _ i.property⟩)
    (fun _ _ e => Subtype.ext (congrArg (fun i : {v // P v} => i.val) e))

theorem countStrict {x : V l} (h : ∀ i, Q i → P i) (a : P x) (b : ¬Q x) :
    setSize Q < setSize P := by
  let f : {i // Q i} ⊕ Fin 1 → {i // P i} :=
    Sum.elim (fun i => ⟨i.val,h _ i.property⟩) (fun _ => ⟨x,a⟩)
  apply Adaptive.compare ((hasSize Q).sum (finSize 1)) (hasSize P) f
  intro i j e
  have w := congrArg Subtype.val e
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (Subtype.ext w)
    | inr j => exact False.elim (b ((show i.val = x from w) ▸ i.property))
  | inr i =>
    cases j with
    | inl j => exact False.elim (b ((show x = j.val from w) ▸ j.property))
    | inr j => exact congrArg Sum.inr ((by decide +kernel : ∀ i j : Fin 1, i = j) i j)

theorem oneLess {x : V l} (a : P x) : setSize (minus P x) < setSize P :=
  countStrict (fun _ b => b.1) a (fun v => v.2 rfl)

theorem noPoint (h : ¬∃ i, S i) : cost S = 0 :=
  Nat.eq_zero_of_le_zero ((leastCost S).2 _ (pullCover
    (fun i a => h ⟨i,a⟩) (nilOpt (stage k)).1.1))

theorem exposeOne (bound : cost S ≤ n) (p : Plain S) (b : TriangleFree S)
    (h : setSize S < 2*cost S) : ∃ x, Single S x := by
  induction n generalizing S with
  | zero =>
    rw [Nat.eq_zero_of_le_zero bound] at h
    exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    by_cases g : ∃ i, S i
    · obtain ⟨x,a⟩ := g
      rcases peel p b a with c|⟨y,t,edge,e⟩
      · exact ⟨x,c⟩
      let T := minus (minus S x) y
      have sub : ∀ i, T i → S i := fun _ v => v.1.1
      have r : minus S x y :=
        ⟨t,fun q => antiDiag x ((show y = x from q) ▸ edge)⟩
      have d : setSize T + 2 ≤ setSize S :=
        Nat.le_trans (Nat.succ_le_succ (oneLess r)) (oneLess a)
      have u : cost S ≤ cost T + 1 := addPair edge (fun _ v i j => ⟨⟨v,i⟩,j⟩)
      have small : setSize T < 2*cost T := by
        apply Nat.lt_of_not_le
        intro w
        have l := Nat.mul_le_mul_left 2 u
        rw [Nat.mul_succ] at l
        exact Nat.not_le_of_gt h (Nat.le_trans l (Nat.le_trans (Nat.add_le_add_right w 2) d))
      obtain ⟨i,j⟩ := ih (Nat.le_of_succ_le_succ (Nat.le_trans e bound))
        (p.sub sub) (b.sub sub) small
      have m : cost (minus S i) ≤ cost (minus T i) + 1 :=
        addPair edge (fun _ v a1 a2 => ⟨⟨⟨v.1,a1⟩,a2⟩,v.2⟩)
      exact ⟨i,Nat.le_trans (Nat.succ_le_succ (Nat.le_trans m j)) e⟩
    rw [noPoint g] at h
    exact False.elim (Nat.not_lt_zero _ h)

theorem exposeTwo (p : Plain S) (b : TriangleFree S) (h : setSize S + 1 < 2*cost S) :
    ∃ x y, Double S x y := by
  obtain ⟨x,t⟩ := exposeOne (Nat.le_refl _) p b (Nat.lt_trans (Nat.lt_succ_self _) h)
  have sub : ∀ i, minus S x i → S i := fun _ v => v.1
  have a : cost S ≤ cost (minus S x) + 1 := addAxis x (fun _ v d => ⟨v,d⟩)
  have small : setSize (minus S x) < 2*cost (minus S x) := by
    apply Nat.lt_of_not_le
    intro r
    have l := Nat.mul_le_mul_left 2 a
    rw [Nat.mul_succ] at l
    exact Nat.not_le_of_gt h (Nat.le_trans l (Nat.le_trans (Nat.add_le_add_right r 2)
      (Nat.succ_le_succ (oneLess t.mem))))
  obtain ⟨y,d⟩ := exposeOne (Nat.le_refl _) (p.sub sub) (b.sub sub) small
  exact ⟨x,y,Nat.le_trans (Nat.succ_le_succ d) t⟩

def Separated (P Q : V l → Prop) := ∀ i j, P i → Q j → i ≠ j ∧ ¬ Anti i j

def Split (S : V l → Prop) [DecidablePred S] :=
  ∃ (P Q : V l → Prop) (_ : DecidablePred P) (_ : DecidablePred Q),
    (∀ i, S i ↔ P i ∨ Q i) ∧ Separated P Q ∧
    setSize P < setSize S ∧ setSize Q < setSize S

theorem splitCritical (p : Plain S) (b : TriangleFree S) (a : ∀ i, S i → Single S i)
    (x y : V (stage k)) (h : Double S x y) : Split S := by
  let P := fun i => Double S i y
  have sub : ∀ i, P i → S i := fun _ t => Double.exposed t |>.mem
  have d : DecidablePred P := fun _ => doubleDec _ _ _
  refine ⟨P,Drop S P,d,dropDec _ _,?_,?_,?_,?_⟩
  · intro i
    constructor
    · intro t; by_cases u : P i
      · exact .inl u
      exact .inr ⟨t,u⟩
    exact fun t => t.elim (sub i) And.left
  · intro i j u v
    exact ⟨fun e => v.2 (e ▸ u),fun w => v.2 (neighbor p b u (a j v.1) w)⟩
  · exact countStrict sub h.flip.exposed.mem (fun g => Double.distinct g rfl)
  exact countStrict (fun _ t => t.1) h.exposed.mem (fun g => g.2 h)

end SedenionPG32.CD.Ratio
