import SedenionPG32.CDAmplify

/- A schema consists of required coordinates, forbidden coordinates and
   free coordinates. Certify the entire interval between its two masks. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive

variable {k n m c p : Nat} {l : Level}

def Between (L S U : V l → Prop) := (∀ i, L i → S i) ∧ ∀ i, S i → U i

theorem pullCover {S U : V l → Prop} (h : ∀ i, S i → U i)
    (u : Covered U c) : Covered S c := by
  obtain ⟨X,e,F,t,f⟩ := u
  exact ⟨X,e,F,t,fun i a => f i (h i a)⟩

theorem safe {L S U : V l → Prop} (d : Between L S U) (t : Minimum S n)
    (a : Maximum S m) (u : Covered U c) (v : Packed L p) (w : 3*c ≤ 4*p) :
    3*n ≤ 4*m :=
  Nat.le_trans (Nat.mul_le_mul_left 3 (t.2 _ (pullCover d.2 u)))
    (Nat.le_trans w (Nat.mul_le_mul_left 4 (a.2 _ (packedSub d.1 v))))

theorem bad {L S U : V l → Prop} (d : Between L S U) (t : Minimum S n)
    (a : Maximum S m) (u : Minimum L c) (v : Maximum U p) (w : 4*p < 3*c) :
    4*m < 3*n :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 (v.2 _ (packedSub d.2 a.1)))
    (Nat.lt_of_lt_of_le w (Nat.mul_le_mul_left 3 (u.2 _ (pullCover d.1 t.1))))

theorem smallDimensions {S : V (stage k) → Prop} [DecidablePred S]
    (t : Minimum S n) (a : Maximum S m) (u : k ≤ 3) : 3*n ≤ 4*m := by
  cases Nat.lt_or_ge k 3 with
  | inl e => exact smallStage t a (Nat.le_of_lt_succ e)
  | inr e =>
    have h := Nat.le_antisymm u e
    subst k
    exact sixtyFour t a

theorem risk {S : V (stage k) → Prop} [DecidablePred S]
    (t : Minimum S n) (a : Maximum S m) (f : 4*m < 3*n) :
    4 ≤ k ∧ 5 ≤ m ∧ 7 ≤ n ∧ width k S < 8*singles k S ∧ 4*m < 3*2^k := by
  have r := Nat.not_le_of_gt f
  have u : 5 ≤ m := Nat.lt_of_not_le (fun h => r (smallRatio t a h))
  refine ⟨Nat.lt_of_not_le (fun h => r (smallDimensions t a h)),u,?_,
    Nat.lt_of_not_le (fun h => r (threshold t a h)),
    Nat.lt_of_lt_of_le f (Nat.mul_le_mul_left 3 (t.2 _ (bands k S)))⟩
  apply Nat.lt_of_not_le
  intro h
  exact r (Nat.le_trans (Nat.mul_le_mul_left 3 h)
    (Nat.le_trans (by decide : 3*6 ≤ 4*5) (Nat.mul_le_mul_left 4 u)))

end SedenionPG32.CD.Ratio
