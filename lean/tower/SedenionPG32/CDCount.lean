import SedenionPG32.CDMaximal
namespace SedenionPG32.CD
open V
variable {n : Level}

def depth : Level → Nat
  | .base => 0
  | .next l => depth l + 1

def index : {n : Level} → V n → Nat
  | _, pt => 0
  | _, lo i => index i
  | .next l, hi i => index i + 2^depth l

theorem bound (i : V n) : index i < 2^depth n := by
  induction i with
  | pt => exact Nat.zero_lt_succ 0
  | @lo l i ih =>
    rw [index, depth, Nat.pow_succ, Nat.mul_two]
    exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)
  | @hi l i ih =>
    rw [index, depth, Nat.pow_succ, Nat.mul_two]
    exact Nat.add_lt_add_right ih _

theorem upper (i : V n) : ¬index (hi i) < 2^depth n :=
  Nat.not_lt_of_ge (Nat.le_add_left _ _)

/-- A bijective numbering, with every natural number below m attained exactly once. -/
structure Numbers (α : Type) (m : Nat) (f : α → Nat) : Prop where
  lt : ∀ x, f x < m
  inj : ∀ x y, f x = f y → x = y
  onto : ∀ i, i < m → ∃ x, f x = i

def Size (α : Type) (m : Nat) : Prop := ∃ f : α → Nat, Numbers α m f

theorem unadd (a b : Nat) : ∀ c : Nat, a+c = b+c → a = b
  | 0 => fun h => h
  | c+1 => fun h => unadd _ _ c (Nat.succ.inj h)

theorem sum_numbers {A B : Type} {m r : Nat} {f : A → Nat} {g : B → Nat}
    (a : Numbers A m f) (b : Numbers B r g) :
    Numbers (A ⊕ B) (m+r) (Sum.elim f (fun x => g x + m)) := by
  have sep : ∀ x y, f x ≠ g y + m := fun x y =>
    Nat.ne_of_lt (Nat.lt_of_lt_of_le (a.lt x) (Nat.le_add_left _ _))
  constructor
  · intro x
    cases x with
    | inl x => exact Nat.lt_of_lt_of_le (a.lt x) (Nat.le_add_right _ _)
    | inr y => rw [Nat.add_comm m r]; exact Nat.add_lt_add_right (b.lt y) _
  · intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (a.inj x y h)
      | inr y => exact False.elim (sep x y h)
    | inr x =>
      cases y with
      | inl y => exact False.elim (sep y x h.symm)
      | inr y => exact congrArg Sum.inr (b.inj x y (unadd _ _ m h))
  · intro i h
    cases Nat.lt_or_ge i m with
    | inl e => obtain ⟨x,p⟩ := a.onto i e; exact ⟨Sum.inl x,p⟩
    | inr e =>
      obtain ⟨k,hk⟩ := Nat.le.dest e
      subst i
      obtain ⟨y,p⟩ := b.onto k (Nat.lt_of_add_lt_add_left h)
      exact ⟨Sum.inr y,(congrArg (· + m) p).trans (Nat.add_comm _ _)⟩

theorem Size.sum {A B : Type} {m r : Nat} (a : Size A m) (b : Size B r) :
    Size (A ⊕ B) (m+r) := by
  obtain ⟨_,p⟩ := a; obtain ⟨_,q⟩ := b; exact ⟨_,sum_numbers p q⟩

theorem index_z : index (@z n) = 0 := by
  induction n with
  | base => rfl
  | next _ ih => exact ih

theorem index_numbers (n : Level) : Numbers (V n) (2^depth n) index := by
  induction n with
  | base =>
    exact ⟨bound, by intro i j; cases i; cases j; exact fun _ => rfl,
      by intro i h; exact ⟨pt,(Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)).symm⟩⟩
  | next l ih =>
    have q := sum_numbers ih ih
    rw [depth, Nat.pow_succ, Nat.mul_two]
    constructor
    · intro i
      cases i with
      | lo a => exact q.lt (.inl a)
      | hi a => exact q.lt (.inr a)
    · intro i j h
      cases i with
      | lo i =>
        cases j with
        | lo j => exact congrArg lo (ih.inj i j h)
        | hi j => have e := q.inj (.inl i) (.inr j) h; cases e
      | hi i =>
        cases j with
        | lo j => have e := q.inj (.inr i) (.inl j) h; cases e
        | hi j => exact congrArg hi (ih.inj i j (unadd _ _ (2^depth l) h))
    · intro i h
      obtain ⟨a,e⟩ := q.onto _ h
      cases a with
      | inl j => exact ⟨lo j,e⟩
      | inr j => exact ⟨hi j,e⟩

theorem depth_level (k : Nat) : depth (level k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem depth_stage (k : Nat) : depth (stage k) = k+3 :=
  congrArg (· + 3) (depth_level k)

theorem stage_size (k : Nat) : Size (V (stage k)) (2^(k+3)) := by
  rw [← depth_stage k]; exact ⟨_,index_numbers _⟩

theorem punctured (k : Nat) : Size {i : V (stage k) // i ≠ z} (2^(k+3)-1) := by
  rw [← depth_stage k]
  have p := index_numbers (stage k)
  have pos : ∀ x : {i : V (stage k) // i ≠ z}, 0 < index x.val := by
    intro x
    have e : index x.val ≠ 0 := fun t => x.property (p.inj _ _ (t.trans index_z.symm))
    exact Nat.pos_of_ne_zero e
  refine ⟨fun x => (index x.val).pred, ?_, ?_, ?_⟩
  · intro x
    have h := bound x.val
    have t := pos x
    have e := Nat.succ_pred_eq_of_pos t
    have v := Nat.succ_pred_eq_of_pos (Nat.two_pow_pos (depth (stage k)))
    apply Nat.lt_of_succ_lt_succ
    change (index x.val).pred.succ < (2^depth (stage k)).pred.succ
    rw [e,v]; exact h
  · intro x y h
    apply Subtype.ext
    apply p.inj
    exact (Nat.succ_pred_eq_of_pos (pos x)).symm.trans
      ((congrArg Nat.succ h).trans (Nat.succ_pred_eq_of_pos (pos y)))
  · intro i h
    have v := Nat.succ_pred_eq_of_pos (Nat.two_pow_pos (depth (stage k)))
    have u : i.succ < (2^depth (stage k)).pred.succ := Nat.succ_lt_succ h
    rw [v] at u
    obtain ⟨j,hj⟩ := p.onto _ u
    have d : j ≠ z := by
      intro e; subst j; rw [index_z] at hj; cases hj
    exact ⟨⟨j,d⟩,congrArg Nat.pred hj⟩

/-- Recurrences come from the disjoint sum types of codes. -/
def blocks : Nat → Nat
  | 0 => 1
  | k+1 => blocks k + (2^(k+3)-1)

theorem count_blocks (k : Nat) : Size (Block k) (blocks k) := by
  induction k with
  | zero =>
    exact ⟨fun _ => 0,fun _ => Nat.zero_lt_succ _,fun x y _ => @Subsingleton.elim Unit _ x y,
      fun _ h => ⟨(),(Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)).symm⟩⟩
  | succ k ih => exact ih.sum (punctured k)

end SedenionPG32.CD
