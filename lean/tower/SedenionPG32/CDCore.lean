import SedenionPG32.CDShort

/- The ratio of the whole demand is bounded by the worst ratio on
   cover-critical induced pieces with no simultaneous singletons. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive

variable {k a b p q n : Nat} {l : Level} {R P Q : V l → Prop}
  {S : V (stage k) → Prop} [DecidablePred S]

theorem separatedPack (h : ∀ i, R i ↔ P i ∨ Q i) (d : Separated P Q)
    (x : Packed P p) (y : Packed Q q) : Packed R (p+q) := by
  obtain ⟨f,u,s⟩ := x
  obtain ⟨g,v,t⟩ := y
  obtain ⟨j,z0⟩ := enumerate ((finSize p).sum (finSize q))
  let G : Fin p ⊕ Fin q → V l := Sum.elim f g
  have ok (i) : R (G i) ∧ G i ≠ z := by
    cases i with
    | inl i => exact ⟨(h _).mpr (.inl (u i).1),(u i).2⟩
    | inr i => exact ⟨(h _).mpr (.inr (v i).1),(v i).2⟩
  have sep (i r) (m : i ≠ r) : G i ≠ G r ∧ ¬Anti (G i) (G r) := by
    cases i with
    | inl i =>
      cases r with
      | inl r => exact s i r (fun e => m (congrArg Sum.inl e))
      | inr r => exact d _ _ (u i).1 (v r).1
    | inr i =>
      cases r with
      | inl r =>
        have e := d _ _ (u r).1 (v i).1
        exact ⟨Ne.symm e.1,fun w => e.2 w.symm⟩
      | inr r => exact t i r (fun e => m (congrArg Sum.inr e))
  exact ⟨fun i => G (j i),fun i => ok _,fun i r m => sep _ _ (fun e => m (z0 i r e))⟩

def Core (S : V (stage k) → Prop) [DecidablePred S] :=
  (∀ i, S i → Single S i) ∧ (∀ i j, ¬Double S i j) ∧ 2*cost S ≤ setSize S + 1

def Bound (a b : Nat) (S : V (stage k) → Prop) [DecidablePred S] :=
  ∃ m, Packed S m ∧ a * cost S ≤ b * m

theorem boundJoin {P Q : V (stage k) → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ i, S i ↔ P i ∨ Q i) (d : Separated P Q)
    (x : Bound a b P) (y : Bound a b Q) : Bound a b S := by
  obtain ⟨u,s,j⟩ := x
  obtain ⟨v,t,g⟩ := y
  have r := (leastCost S).2 _ (uniteCover (leastCost P).1 (leastCost Q).1 (fun i => (h i).mp))
  refine ⟨_,separatedPack h d s t,Nat.le_trans (Nat.mul_le_mul_left a r) ?_⟩
  rw [Nat.mul_add,Nat.mul_add]
  exact Nat.add_le_add j g

theorem coreInduction (n : Nat) (size : setSize S ≤ n) (p : Plain S) (b0 : TriangleFree S)
    (localBound : ∀ (T : V (stage k) → Prop) [DecidablePred T],
      (∀ i, T i → S i) → Core T → Bound a b T) : Bound a b S := by
  induction n generalizing S with
  | zero =>
    have e : ¬∃ i, S i := by
      rintro ⟨i,h⟩; exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (oneLess h) size)
    refine ⟨0,vac S,?_⟩
    rw [noPoint e]; exact Nat.zero_le _
  | succ n ih =>
    have step (T : V (stage k) → Prop) [DecidablePred T] (d : ∀ i, T i → S i)
        (u : setSize T < setSize S) : Bound a b T :=
      ih (Nat.le_of_succ_le_succ (Nat.le_trans u size)) (p.sub d) (b0.sub d)
        (fun W _ e => localBound W (fun i w => d i (e i w)))
    by_cases e : ∃ x, S x ∧ ¬Single S x
    · obtain ⟨x,v,w⟩ := e
      have sub : ∀ i, minus S x i → S i := fun _ u => u.1
      obtain ⟨m,t,r⟩ := step _ sub (oneLess v)
      exact ⟨m,packedSub sub t,
        Nat.le_trans (Nat.mul_le_mul_left a (Nat.le_of_not_lt w)) r⟩
    have one (i) (v : S i) : Single S i := by
      by_cases t : Single S i
      · exact t
      exact False.elim (e ⟨i,v,t⟩)
    by_cases t : ∃ x y, Double S x y
    · obtain ⟨x,y,w⟩ := t
      obtain ⟨U,W,d,f,g,r,l,m⟩ := splitCritical p b0 one x y w
      exact boundJoin g r (step U (fun i h => (g i).mpr (.inl h)) l)
        (step W (fun i h => (g i).mpr (.inr h)) m)
    exact localBound S (fun _ u => u)
      ⟨one,fun i j u => t ⟨i,j,u⟩,Nat.le_of_not_lt (fun u => t (exposeTwo p b0 u))⟩

theorem coreBound (p : Plain S) (b0 : TriangleFree S)
    (localBound : ∀ (T : V (stage k) → Prop) [DecidablePred T],
      (∀ i, T i → S i) → Core T → Bound a b T)
    (x : Minimum S n) (y : Maximum S q) : a*n ≤ b*q := by
  obtain ⟨m,t,r⟩ := coreInduction _ (Nat.le_refl _) p b0 localBound
  exact Nat.le_trans (Nat.mul_le_mul_left a (x.2 _ (leastCost S).1))
    (Nat.le_trans r (Nat.mul_le_mul_left b (y.2 _ t)))

end SedenionPG32.CD.Ratio
