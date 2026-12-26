import SedenionPG32.CDComplete
namespace SedenionPG32.CD.Real
open Q
variable {x y : Real}

theorem transfer (h : ∀ i, ∃ d a, 0 < d ∧ Rep (x.val i) d a ∧ Rep (y.val i) d a) :
    x ≈ᵣ y := by
  refine fun k => ⟨0,fun i _ => ?_⟩
  obtain ⟨d,a,p,g,t⟩ := h i
  exact exact_near p g t k

theorem addC (x y : Real) : x+y ≈ᵣ y+x := by
  apply transfer; intro i
  obtain ⟨d,a,b,p,h,g⟩ := common (x.val i) (y.val i)
  refine ⟨_,_,p,h.add g,?_⟩; rw [Z.add_comm a]; exact g.add h

theorem addA (x y z : Real) : x+y+z ≈ᵣ x+(y+z) := by
  apply transfer; intro i
  obtain ⟨d,a,b,c,p,h,g,u⟩ := triple (x.val i) (y.val i) (z.val i)
  refine ⟨_,_,p,(h.add g).add u,?_⟩; rw [Z.add_assoc]; exact h.add (g.add u)

theorem addZ (x : Real) : x+0 ≈ᵣ x := by
  apply transfer; intro i
  have h := own (x.val i)
  refine ⟨_,_,(x.val i).pos,h.add (zero _),?_⟩; rw [Z.add_zero]; exact h

theorem addN (x : Real) : x + -x ≈ᵣ 0 := by
  apply transfer; intro i
  have h := own (x.val i)
  refine ⟨_,_,(x.val i).pos,h.add h.neg,?_⟩; rw [Z.add_right_neg]; exact zero _

theorem negN (x : Real) : - -x ≈ᵣ x := by
  apply transfer; intro i
  have h := own (x.val i)
  refine ⟨_,_,(x.val i).pos,h.neg.neg,?_⟩; rw [Int.neg_neg]; exact h

theorem negZ : -(0 : Real) ≈ᵣ 0 := by
  apply transfer; intro i; exact ⟨1,0,Nat.zero_lt_succ _,(zero 1).neg,zero 1⟩

theorem negA (x y : Real) : -(x+y) ≈ᵣ -x + -y := by
  apply transfer; intro i
  obtain ⟨d,a,b,p,h,g⟩ := common (x.val i) (y.val i)
  refine ⟨_,_,p,(h.add g).neg,?_⟩; rw [Z.neg_add]; exact h.neg.add g.neg

theorem mulC (x y : Real) : x*y ≈ᵣ y*x := by
  apply transfer; intro i
  obtain ⟨d,a,b,p,h,g⟩ := common (x.val i) (y.val i)
  refine ⟨_,_,Nat.mul_pos p p,h.mul g,?_⟩; rw [Z.mul_comm a]; exact g.mul h

theorem mulA (x y z : Real) : x*y*z ≈ᵣ x*(y*z) := by
  apply transfer; intro i
  obtain ⟨d,a,b,c,p,h,g,u⟩ := triple (x.val i) (y.val i) (z.val i)
  refine ⟨_,_,Nat.mul_pos (Nat.mul_pos p p) p,(h.mul g).mul u,?_⟩
  rw [Z.mul_assoc,Z.nat_mul_assoc]; exact h.mul (g.mul u)

theorem mulI (x : Real) : 1*x ≈ᵣ x := by
  apply transfer; intro i
  have h := own (x.val i)
  refine ⟨_,_,Nat.mul_pos (Nat.zero_lt_succ 0) (x.val i).pos,(of_int 1).mul h,?_⟩
  rw [Nat.one_mul,Int.one_mul]; exact h

theorem mulZ (x : Real) : x*0 ≈ᵣ 0 := by
  apply transfer; intro i
  have h := own (x.val i)
  refine ⟨_,_,Nat.mul_pos (x.val i).pos (Nat.zero_lt_succ 0),h.mul (zero _),?_⟩
  rw [Z.mul_comm _ 0,Integer.zMul]; exact zero _

theorem mulN (x y : Real) : x * -y ≈ᵣ -(x*y) := by
  apply transfer; intro i
  obtain ⟨d,a,b,p,h,g⟩ := common (x.val i) (y.val i)
  refine ⟨_,_,Nat.mul_pos p p,h.mul g.neg,?_⟩
  rw [Z.mul_neg]; exact (h.mul g).neg

theorem dist (x y z : Real) : x*(y+z) ≈ᵣ x*y+x*z := by
  apply transfer; intro i
  obtain ⟨d,a,b,c,p,h,g,u⟩ := triple (x.val i) (y.val i) (z.val i)
  refine ⟨_,_,Nat.mul_pos p p,h.mul (g.add u),?_⟩
  rw [Z.mul_add]; exact (h.mul g).add (h.mul u)

theorem rat_faithful (a b : Q) : rat a ≈ᵣ rat b ↔ a.a*Int.ofNat b.d = b.a*Int.ofNat a.d := by
  constructor
  · intro p
    obtain ⟨m,g⟩ := p (a.d*b.d+1)
    have h := g m (Nat.le_refl _)
    let c := a.a*Int.ofNat b.d
    let d := b.a*Int.ofNat a.d
    have u : Rep b (a.d*b.d) d := by rw [Nat.mul_comm]; exact (own b).scale a.d
    have e := (close (Nat.mul_pos a.pos b.pos) ((own a).scale b.d) u).mp h
    have t : (c + -d).natAbs = 0 := by
      cases v : (c + -d).natAbs with
      | zero => rfl
      | succ n =>
        have r : a.d*b.d+1 ≤ (c + -d).natAbs*(a.d*b.d+1) := by
          rw [v]
          have s := Nat.mul_le_mul_right (a.d*b.d+1) (Nat.zero_lt_succ n)
          rw [Nat.one_mul] at s; exact s
        exact False.elim (Nat.not_succ_le_self _ (Nat.le_trans r e))
    have r : c + -d = 0 := by
      generalize c + -d = w at t ⊢
      cases w with
      | ofNat n => exact congrArg Int.ofNat t
      | negSucc n => cases t
    have q := congrArg (fun w => w+d) r
    change c + -d + d = 0 + d at q
    rw [Z.add_assoc,Z.add_comm (-d),Z.add_right_neg,Z.add_zero,Z.zero_add] at q
    exact q
  · intro e
    apply transfer; intro i
    refine ⟨_,_,Nat.mul_pos a.pos b.pos,(own a).scale b.d,?_⟩
    rw [e,Nat.mul_comm]; exact (own b).scale a.d

end SedenionPG32.CD.Real
