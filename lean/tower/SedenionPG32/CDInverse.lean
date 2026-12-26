import SedenionPG32.CDRealRing
namespace SedenionPG32.CD

namespace Q
def reciprocal (q : Q) : Q :=
  if p : 0 < q.a.natAbs then
    ⟨q.a*Int.ofNat q.d,q.a.natAbs*q.a.natAbs,Nat.mul_pos p p⟩
  else 0

theorem square (a : Int) : a*a = Int.ofNat (a.natAbs*a.natAbs) := by cases a <;> rfl

theorem away_pos {q : Q} {k : Nat} (h : ¬Small k q) : 0 < q.a.natAbs := by
  apply Nat.pos_of_ne_zero
  intro e; apply h; unfold Small; rw [e,Nat.zero_mul]; exact Nat.zero_le _

theorem reciprocal_exact {q : Q} {k : Nat} (h : ¬Small k q) :
    (q * reciprocal q).a = Int.ofNat (q * reciprocal q).d := by
  unfold reciprocal; rw [dite_eq_left (away_pos h)]
  change q.a*(q.a*Int.ofNat q.d) = Int.ofNat q.d * Int.ofNat (q.a.natAbs*q.a.natAbs)
  rw [← Z.mul_assoc,square,Z.mul_comm]

theorem reciprocal_bound {q : Q} {k : Nat} (h : ¬Small k q) : Bound k (reciprocal q) := by
  unfold reciprocal; rw [dite_eq_left (away_pos h)]
  change (q.a*Int.ofNat q.d).natAbs ≤ k*(q.a.natAbs*q.a.natAbs)
  rw [Z.abs_prod,← Z.nat_mul_assoc,Nat.mul_comm k,Nat.mul_comm (q.a.natAbs*k)]
  exact Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.lt_of_not_le h))
end Q

namespace Real
open Q

theorem reciprocal_rat {q : Q} {k : Nat} (h : ¬Small k q) :
    rat q * rat (reciprocal q) ≈ᵣ 1 := by
  apply transfer; intro i
  let a := q * reciprocal q
  refine ⟨_,_,a.pos,own a,?_⟩
  change Rep 1 a.d a.a
  change (1 : Int)*Int.ofNat a.d = a.a*1
  rw [Int.one_mul,Z.mul_comm,Int.one_mul]; exact (reciprocal_exact h).symm

theorem reciprocal_near {x y : Q} {b k : Nat} (u : ¬Small b x) (v : ¬Small b y)
    (h : Near ((k+k+(k+k))*(b*b)) x y) : Near k (reciprocal x) (reciprocal y) := by
  let a := rat (reciprocal x)
  let c := rat (reciprocal y)
  have p : rat x * (a*c) ≈ᵣ c :=
    ((mulA _ a c).symm.trans ((reciprocal_rat u).mul (reflexive c))).trans (mulI c)
  have q : rat y * (a*c) ≈ᵣ a :=
    ((reflexive (rat y)).mul (mulC a c)).trans
      (((mulA _ c a).symm.trans ((reciprocal_rat v).mul (reflexive a))).trans (mulI a))
  have m := h.scale ((reciprocal_bound u).mul (reciprocal_bound v))
  obtain ⟨n,r⟩ := p (k+k+(k+k))
  obtain ⟨l,t⟩ := q (k+k+(k+k))
  have f : Near (k+k) (x * (reciprocal x * reciprocal y)) (reciprocal y) :=
    (r n (Nat.le_refl _)).weaken (Nat.le_add_right _ _)
  exact triangle (triangle (t l (Nat.le_refl _)).symm m.symm) f

/-- A multiplicative inverse is constructed from a separation witness. -/
theorem invert {x : Real} (p : Apart x) : ∃ y, x*y ≈ᵣ 1 := by
  obtain ⟨b,n,h⟩ := p
  let y : Real :=
    { val := fun i => reciprocal (x.val i)
      mu := fun k => n + x.mu ((k+k+(k+k))*(b*b))
      reg := fun _ i j a c => reciprocal_near
        (h i (Nat.le_trans (Nat.le_add_right _ _) a))
        (h j (Nat.le_trans (Nat.le_add_right _ _) c))
        (x.reg _ _ _ (Nat.le_trans (Nat.le_add_left _ _) a)
          (Nat.le_trans (Nat.le_add_left _ _) c)) }
  refine ⟨y,fun k => ⟨n,fun i e => ?_⟩⟩
  obtain ⟨m,t⟩ := reciprocal_rat (h i e) k
  exact t m (Nat.le_refl _)

end Real
end SedenionPG32.CD
