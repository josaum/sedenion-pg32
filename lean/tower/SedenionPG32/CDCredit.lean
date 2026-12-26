import SedenionPG32.CDCutGame

/- Account for actual savings in a proposed cover and the surplus votes
   over the two-label estimate. Integer rounding contributes seven. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive

theorem ledger {c m w s r e v : Nat} (cost : c+r = w) (extra : 11*w + e = v+4*s)
    (cap : v ≤ 14*m) (gap : 4*m < 3*c) :
    w + 21*r + 2*e + 7 ≤ 8*s := by
  have a : 2*(11*w+e) ≤ 2*(14*m+4*s) :=
    Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_of_eq extra) (Nat.add_le_add_right cap _))
  rw [Nat.mul_add,Nat.mul_add,← Z.nat_mul_assoc,← Z.nat_mul_assoc,← Z.nat_mul_assoc] at a
  have b : 7*(4*m+1) ≤ 7*(3*c) := Nat.mul_le_mul_left 7 gap
  rw [Nat.mul_add,Nat.mul_one,← Z.nat_mul_assoc,← Z.nat_mul_assoc] at b
  have h : 22*w+2*e+7 ≤ 21*c + 8*s :=
    Nat.le_trans (Nat.add_le_add_right a 7)
      (by rw [Nat.add_right_comm (28*m) (8*s) 7]; exact Nat.add_le_add_right b _)
  have q : 22*w = 21*c + (w + 21*r) := by
    rw [← cost,show 22 = 21+1 from rfl,Z.nat_add_mul,Nat.one_mul,Nat.mul_add,
      Nat.add_assoc,Nat.add_comm (21*r)]
  rw [q,Nat.add_assoc (21*c),Nat.add_assoc (21*c)] at h
  exact cutLeft h

theorem exposure {k n m c : Nat} {S : V (stage k) → Prop} [DecidablePred S]
    (t : Minimum S n) (a : Maximum S m) (f : 4*m < 3*n)
    (h : Covered S c) (u : c ≤ width k S) :
    ∃ r e, c+r = width k S ∧ 11*width k S + e = votes k S + 4*singles k S ∧
      width k S + 21*r + 2*e + 7 ≤ 8*singles k S := by
  obtain ⟨r,b⟩ := Nat.le.dest u
  obtain ⟨e,d⟩ := Nat.le.dest (average k S)
  exact ⟨r,e,b,d,ledger b d (voteBound a)
    (Nat.lt_of_lt_of_le f (Nat.mul_le_mul_left 3 (t.2 _ h)))⟩

end SedenionPG32.CD.Ratio
