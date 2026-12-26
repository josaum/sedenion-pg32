import SedenionPG32.CDHeptagon

/- Exact two-step and three-step neighborhoods. If no seven-walk exists,
   each layer is independent and the first has room for at most two points. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive Passes

variable {k n m : Nat} {S : V (stage k) → Prop} [DecidablePred S]

variable {l : Level} {P Q R : V l → Prop} [DecidablePred P] [DecidablePred Q] [DecidablePred R]

theorem countSplit (h : ∀ i, P i → Q i ∨ R i) : setSize P ≤ setSize Q + setSize R := by
  unfold setSize
  rw [← Sparse.Action.sum_add]
  apply sumLe
  intro i
  unfold GL.bit
  by_cases a : P i
  · rw [ite_eq_left a]
    rcases h _ a with b|b
    · rw [ite_eq_left b]; exact Nat.le_add_right _ _
    rw [ite_eq_left b]; exact Nat.le_add_left _ _
  rw [ite_eq_right a]; exact Nat.zero_le _

def layer2 (P : V l → Prop) (x j : V l) := P j ∧ ∃ i, P i ∧ Anti x i ∧ Anti i j
def layer3 (P : V l → Prop) (x j : V l) := P j ∧ ∃ i, layer2 P x i ∧ Anti i j

instance l2Dec (P : V l → Prop) [DecidablePred P] (x : V l) : DecidablePred (layer2 P x) := by
  intro j; unfold layer2 Anti; infer_instance

instance l3Dec (P : V l → Prop) [DecidablePred P] (x : V l) : DecidablePred (layer3 P x) := by
  intro j; unfold layer3 Anti; infer_instance

variable {x : V l}

omit [DecidablePred P] in
theorem l2Free (p : NoFive P) (a : P x) : FreeList (layer2 P x) := by
  rintro i j ⟨u,r,b,c,d⟩ ⟨v,s,e,f,g⟩ _ q
  exact p x r i j s a b u v e c d q g.symm f.symm

omit [DecidablePred P] in
theorem l3Free (p : ¬WalkSeven P) (a : P x) : FreeList (layer3 P x) := by
  rintro i j ⟨u,r,⟨b,v,h,w,y⟩,c⟩ ⟨d,s,⟨e,t,g,m,z0⟩,f⟩ _ q
  exact p ⟨x,v,r,i,j,s,t,a,h,b,u,d,e,g,w,y,c,q,f.symm,z0.symm,m.symm⟩

theorem smallLayer (h : TwoRows k S) (size : setSize S = 7) (a : Maximum S 3)
    (w : ¬WalkSeven S) {x} (p : S x) : setSize (layer2 S x) ≤ 2 := by
  have plain := twoRowsPlain h
  have free := l2Free (twoRowsFive h) p
  have b : setSize (layer2 S x) ≤ 3 :=
    a.2 _ (onSet (hasSize _) free (fun i e => ⟨e.1,plain i e.1⟩))
  have c : setSize (layer3 S x) ≤ 3 :=
    a.2 _ (onSet (hasSize _) (l3Free w p) (fun i e => ⟨e.1,plain i e.1⟩))
  apply Nat.le_of_not_lt
  intro q
  have e (i) (u : S i) : layer2 S x i ∨ layer3 S x i := by
    by_cases d : layer2 S x i
    · exact .inl d
    by_cases g : layer3 S x i
    · exact .inr g
    have j : Packed (keep S i) (setSize (layer2 S x)) := by
      apply onSet (hasSize _) free
      intro t y
      exact ⟨⟨y.1,fun r => d ((show i=t from r).symm ▸ y),
        fun l => g ⟨u,t,y,l.symm⟩⟩,plain t y.1⟩
    have r := a.2 _ ((more _ _).mpr ⟨i,u,plain i u,j⟩)
    exact False.elim (Nat.not_le_of_gt q (Nat.le_of_succ_le_succ r))
  have bad := Nat.le_trans (countSplit e) (Nat.add_le_add b c)
  rw [size] at bad
  exact (by decide : ¬7 ≤ 3+3) bad

end SedenionPG32.CD.Ratio
