import SedenionPG32.CDOrder
import SedenionPG32.CDOrbitCount
-- Recursive index families reduce across stages during elaboration.
set_option backward.isDefEq.respectTransparency false

namespace SedenionPG32.CD.GL
open V

abbrev Slice {X : Type} (q : X → Nat) (r : Nat) := {x : X // q x = r}

theorem sum_slice {X Y : Type} {q : X ⊕ Y → Nat} {r m n : Nat}
    (a : Size (Slice (fun x => q (.inl x)) r) m)
    (b : Size (Slice (fun y => q (.inr y)) r) n) : Size (Slice q r) (m+n) := by
  let f : Slice q r →
      Slice (fun x => q (.inl x)) r ⊕ Slice (fun y => q (.inr y)) r := fun
    | ⟨.inl x,h⟩ => .inl ⟨x,h⟩
    | ⟨.inr y,h⟩ => .inr ⟨y,h⟩
  apply (a.sum b).via f
  · rintro ⟨x,h⟩ ⟨y,p⟩ e
    cases x <;> cases y
    · exact Subtype.ext (congrArg Sum.inl (congrArg Subtype.val (Sum.inl.inj e)))
    · cases e
    · cases e
    · exact Subtype.ext (congrArg Sum.inr (congrArg Subtype.val (Sum.inr.inj e)))
  · rintro (⟨x,h⟩|⟨y,h⟩)
    · exact ⟨⟨.inl x,h⟩,rfl⟩
    · exact ⟨⟨.inr y,h⟩,rfl⟩

def tail : (k : Nat) → Tag k → V (level k)
  | 0, _ => pt
  | k+1, lo x => lo (tail k x)
  | k+1, hi x => hi (tail k x)

def put (b : Bool) : (k : Nat) → V (level k) → Tag k
  | 0, _ => if b then hi pt else lo pt
  | k+1, lo x => lo (put b k x)
  | k+1, hi x => hi (put b k x)

def span (b : Bool) : Nat := if b then 7 else 1

theorem put_tail (b : Bool) (k : Nat) (x : V (level k)) :
    tail k (put b k x) = x ∧ width k (put b k x) = span b := by
  induction k with
  | zero =>
    change V .base at x; cases x; cases b <;> exact ⟨rfl,rfl⟩
  | succ k ih =>
    change V (.next (level k)) at x
    cases x with
    | lo x => exact ⟨congrArg lo (ih x).1,(ih x).2⟩
    | hi x => exact ⟨congrArg hi (ih x).1,(ih x).2⟩

theorem tail_put (b : Bool) (k : Nat) (x : Tag k) (h : width k x = span b) :
    put b k (tail k x) = x := by
  induction k with
  | zero =>
    have p : ∀ (v : Bool) (u : Tag 0), width 0 u = span v → put v 0 (tail 0 u) = u := by decide +kernel
    exact p b x h
  | succ k ih =>
    change V (.next (level (k+1))) at x
    cases x with
    | lo a => exact congrArg lo (ih a h)
    | hi a => exact congrArg hi (ih a h)

theorem cut_inj (b : Bool) (k : Nat) {x y : Tag k} (p : width k x = span b)
    (q : width k y = span b) (e : tail k x = tail k y) : x = y :=
  (tail_put b k x p).symm.trans ((congrArg (put b k) e).trans (tail_put b k y q))

theorem tail_zero (k : Nat) : tail k z = z ∧ width k z = 1 := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih => exact ⟨congrArg lo ih.1,ih.2⟩

theorem cuts (k : Nat) (b : Bool) : Size (Slice (width k) (span b)) (2^k) := by
  have p : Size (V (level k)) (2^k) := by
    have a : 2^k = 2^depth (level k) := by rw [depth_level]
    rw [a]; exact ⟨_,index_numbers _⟩
  exact p.via (fun t => tail k t.val)
    (fun t u e => Subtype.ext (cut_inj b k t.property u.property e))
    (fun x => ⟨⟨put b k x,(put_tail b k x).2⟩,(put_tail b k x).1⟩)

def nzWidth (k : Nat) (t : {x : Tag k // x ≠ z}) := width k t.val

theorem nz_seven (k : Nat) : Size (Slice (nzWidth k) 7) (2^k) := by
  apply (cuts k true).via (fun t => ⟨t.val.val,t.property⟩)
  · intro a b e
    have p := congrArg Subtype.val e
    exact Subtype.ext (Subtype.ext p)
  · intro t
    have d : t.val ≠ z := by
      intro e; have w : width k t.val = 7 := t.property
      rw [e,(tail_zero k).2] at w; exact (show (1 : Nat) ≠ 7 by decide) w
    exact ⟨⟨⟨t.val,d⟩,t.property⟩,rfl⟩

theorem nz_one (k : Nat) : Size (Slice (nzWidth k) 1) (2^k-1) := by
  have d : ∀ t : Slice (nzWidth k) 1, tail k t.val.val ≠ z := by
    intro t e
    exact t.val.property (cut_inj false k t.property (tail_zero k).2 (e.trans (tail_zero k).1.symm))
  apply (short_nonzero k).via (fun t => ⟨tail k t.val.val,d t⟩)
  · exact fun a b e => Subtype.ext (Subtype.ext
      (cut_inj false k a.property b.property (congrArg Subtype.val e)))
  · intro x
    have h := put_tail false k x.val
    have ne : put false k x.val ≠ z :=
      fun e => x.property (h.1.symm.trans ((congrArg (tail k) e).trans (tail_zero k).1))
    exact ⟨⟨⟨_,ne⟩,h.2⟩,Subtype.ext h.1⟩

theorem seven_base : Size (Slice (mult 0) 7) 2 := by
  have h : ∀ a : Fin 3, mult 0 a = 7 → a.val < 2 := by decide +kernel
  refine ⟨fun a => a.val.val,fun a => h _ a.property,fun _ _ e => Subtype.ext (Fin.ext e),?_⟩
  intro i e
  have t : ∀ a : Fin 3, a.val < 2 → mult 0 a = 7 := by decide +kernel
  exact ⟨⟨⟨i,Nat.lt_trans e (by decide)⟩,t _ e⟩,rfl⟩

theorem one_base : Size (Slice (mult 0) 1) 1 := by
  have h : ∀ a : Fin 3, mult 0 a = 1 → a.val = 2 := by decide +kernel
  refine ⟨fun _ => 0,fun _ => Nat.zero_lt_succ _,?_,?_⟩
  · exact fun x y _ => Subtype.ext (Fin.ext ((h _ x.property).trans (h _ y.property).symm))
  · exact fun i e => ⟨⟨⟨2,by decide⟩,rfl⟩,(Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ e)).symm⟩

theorem seven_count (k : Nat) : Size (Slice (mult k) 7) (2^(k+1)) := by
  induction k with
  | zero => exact seven_base
  | succ k ih =>
    have p : 2^(k+1+1) = 2^(k+1) + (2^k + 2^k) :=
      (dbl _).trans (congrArg (2^(k+1) + ·) (dbl k))
    rw [p]
    apply sum_slice ih
    exact sum_slice (cuts k true) (nz_seven k)

def fixed : Nat → Nat
  | 0 => 1
  | k+1 => fixed k + (2^k+(2^k-1))

theorem fixed_formula (k : Nat) : fixed k = 2^(k+1) - (k+1) := by
  have p : fixed k + (k+1) = 2^(k+1) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [fixed,pred_dbl,plus_step _ _ _ (Nat.two_pow_pos _),ih,dbl (k+1)]
  exact ((congrArg (· - (k+1)) p).symm.trans (erase_right _ _)).symm

theorem fixed_count (k : Nat) : Size (Slice (mult k) 1) (2^(k+1) - (k+1)) := by
  rw [← fixed_formula]
  induction k with
  | zero => exact one_base
  | succ k ih =>
    apply sum_slice ih
    exact sum_slice (cuts k false) (nz_one k)

end SedenionPG32.CD.GL
