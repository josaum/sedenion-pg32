import SedenionPG32.CDCredit

set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive

theorem bounds (k : Nat) (S : V (stage k) → Prop) [DecidablePred S] :
    (∃ n m, Minimum S n ∧ Maximum S m) ∧
    ∀ n m, Minimum S n → Maximum S m →
      n ≤ 2*m ∧ 11*n ≤ 14*m + 4*singles k S ∧ (8*singles k S ≤ width k S → 3*n ≤ 4*m) :=
  by
    refine ⟨existsBoth k S,?_⟩
    intro n m t a
    exact ⟨twice t a,charge t a,Ratio.threshold t a⟩

theorem through_64 :
    (∀ (k : Nat) (S : V (stage k) → Prop) [DecidablePred S] (n m : Nat),
      Minimum S n → Maximum S m → k ≤ 3 → 3*n ≤ 4*m) ∧
    (Minimum (demand 0) 4 ∧ Maximum (demand 0) 3) ∧
    (Minimum (demand 1) 8 ∧ Maximum (demand 1) 6) :=
  by
    refine ⟨?_,gap 0,gap 1⟩
    intro k S d n m t a h
    exact smallDimensions t a h

theorem violation {k n m : Nat} {S : V (stage k) → Prop} [DecidablePred S]
    (t : Minimum S n) (a : Maximum S m) (f : 4*m < 3*n) :
    4 ≤ k ∧ 5 ≤ m ∧ 7 ≤ n ∧ width k S < 8*singles k S ∧ 4*m < 3*2^k :=
  by exact risk t a f

theorem intervals {l : Level} {L S U : V l → Prop} {n m c p : Nat}
    (d : Between L S U) (t : Minimum S n) (a : Maximum S m) :
    (Covered U c → Packed L p → 3*c ≤ 4*p → 3*n ≤ 4*m) ∧
    (Minimum L c → Maximum U p → 4*p < 3*c → 4*m < 3*n) :=
  by
     constructor <;> intro u v w
     · exact safe d t a u v w
     · exact bad d t a u v w

theorem replication {k n m : Nat} {S : V (stage k) → Prop} [DecidablePred S]
    (t : Minimum S n) (u : Maximum S m) (r : Nat) (b : Bool) :
    Minimum (repeatSet S r b) (n*2^r) ∧ Maximum (repeatSet S r b) (m*2^r) :=
  by apply amplify t u

theorem constant_iff (a b : Nat) : Additive a b ↔ Line a b := ⟨removeConstant.mp,removeConstant.mpr⟩

theorem asymptotic_iff (a b : Nat) : Sublinear a b ↔ Line a b := ⟨removeError.mp,removeError.mpr⟩

theorem strong_square :
    (∀ X, Code X → mass X ≤ 10) ∧ (∃ X, Code X ∧ mass X = 10) :=
  ⟨fun X h => squareUpper X h,ten,squareLower.1,squareLower.2⟩

theorem fractional :
    (∀ (w : Slot → Nat) (d : Nat), (∀ i, d ≤ w i + w (nextSlot i)) → 7*d ≤ 2*sum7 w) ∧
    (∀ (w : Slot → Nat) (d : Nat), (∀ i, w i + w (nextSlot i) ≤ d) → 2*sum7 w ≤ 7*d) ∧
    (∃ (w : Slot → Nat), (∀ i, w i + w (nextSlot i) = 2) ∧ sum7 w = 7) :=
  ⟨fun w d h => coverLP w d h,fun w d h => packLP w d h,fun _ => 1,fun _ => rfl,rfl⟩

theorem fano_game :
    (∀ (fs : List (Slot → Bool)) (d : Nat),
      (∀ i j, i ≠ j → d ≤ earnings fs i j) → 7*d ≤ 11*fs.length) ∧
    (fanoDeck.length = 7 ∧ ∀ i j, i ≠ j → earnings fanoDeck i j = 11) :=
  ⟨fun fs d h => maximin fs d h,minimaxHit.1,minimaxHit.2⟩

theorem violation_budget {k n m c : Nat} {S : V (stage k) → Prop} [DecidablePred S]
    (t : Minimum S n) (a : Maximum S m) (f : 4*m < 3*n)
    (h : Covered S c) (u : c ≤ width k S) :
    ∃ r e, c+r = width k S ∧ 11*width k S + e = votes k S + 4*singles k S ∧
      width k S + 21*r + 2*e + 7 ≤ 8*singles k S :=
  by exact exposure t a f h u

end SedenionPG32.CD.Ratio
