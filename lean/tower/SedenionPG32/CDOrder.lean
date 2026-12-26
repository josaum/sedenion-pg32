import SedenionPG32.CDRigidity
-- Recursive index families reduce across stages during elaboration.
set_option backward.isDefEq.respectTransparency false

namespace SedenionPG32.CD
open V

/-- Transport a numbering along an explicit bijective parametrization. -/
theorem Size.via {X Y : Type} {m : Nat} (h : Size X m) (g : Y → X)
    (inj : ∀ a b, g a = g b → a = b) (onto : ∀ x, ∃ y, g y = x) : Size Y m := by
  obtain ⟨f,t⟩ := h
  refine ⟨fun a => f (g a),fun a => t.lt _,fun a b e => inj a b (t.inj _ _ e),?_⟩
  intro i p; obtain ⟨x,e⟩ := t.onto i p
  obtain ⟨y,r⟩ := onto x; exact ⟨y,(congrArg f r).trans e⟩

def vSum : {l : Level} → (V l → Nat) → Nat
  | .base,f => f pt
  | .next _,f => vSum (fun i => f (lo i)) + vSum (fun i => f (hi i))

theorem dependent_count {l : Level} (T : V l → Type) (m : V l → Nat)
    (p : ∀ x, Size (T x) (m x)) : Size (Sigma T) (vSum m) := by
  induction l with
  | base =>
    apply (p pt).via (fun ⟨a,u⟩ => by cases a; exact u)
    · rintro ⟨i,x⟩ ⟨j,y⟩ e; cases i; cases j
      change x = y at e; subst y; rfl
    · exact fun x => ⟨⟨pt,x⟩,rfl⟩
  | next l ih =>
    let U := fun i => T (lo i)
    let W := fun i => T (hi i)
    let code : Sigma T → Sigma U ⊕ Sigma W := fun
      | ⟨lo a,x⟩ => .inl ⟨a,x⟩
      | ⟨hi a,x⟩ => .inr ⟨a,x⟩
    let decode : Sigma U ⊕ Sigma W → Sigma T := fun
      | .inl ⟨a,x⟩ => ⟨lo a,x⟩
      | .inr ⟨a,x⟩ => ⟨hi a,x⟩
    have h : ∀ x, decode (code x) = x := by rintro ⟨i,x⟩; cases i <;> rfl
    have a := ih U (fun i => m (lo i)) (fun i => p (lo i))
    have b := ih W (fun i => m (hi i)) (fun i => p (hi i))
    apply (a.sum b).via code
    · exact fun x y e => (h x).symm.trans ((congrArg decode e).trans (h y))
    · rintro (⟨i,x⟩|⟨i,x⟩)
      · exact ⟨⟨lo i,x⟩,rfl⟩
      · exact ⟨⟨hi i,x⟩,rfl⟩

namespace GL
def Independent (a b c : A) :=
  a ≠ z ∧ b ≠ z ∧ b ≠ a ∧ c ≠ z ∧ c ≠ a ∧ c ≠ b ∧ c ≠ a ⊹ b
instance frame_dec (a b c : A) : Decidable (Independent a b c) := by
  unfold Independent; infer_instance

abbrev Mark (p : Prop) := { _u : Unit // p }
def bit (p : Prop) [Decidable p] := if p then 1 else 0
theorem bit_count (p : Prop) [Decidable p] : Size (Mark p) (bit p) := by
  unfold bit; by_cases h : p
  · rw [ite_eq_left h]
    exact ⟨fun _ => 0,fun _ => Nat.zero_lt_succ _,fun a b _ => Subtype.ext (show a.val = b.val by cases a.val; cases b.val; rfl),
      fun i e => ⟨⟨(),h⟩,(Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ e)).symm⟩⟩
  · rw [ite_eq_right h]
    exact ⟨fun _ => 0,fun x => False.elim (h x.property),
      fun x _ _ => False.elim (h x.property),fun _ e => False.elim (Nat.not_lt_zero _ e)⟩

abbrev Frame := Σ a : A, Σ b : A, Σ c : A, Mark (Independent a b c)
def frameNumber := vSum (fun a => vSum (fun b => vSum (fun c => bit (Independent a b c))))

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem frame_count : Size Frame 168 := by
  have d : frameNumber = 168 := by decide +kernel
  rw [← d]; unfold frameNumber
  apply dependent_count; intro a
  apply dependent_count; intro b
  apply dependent_count; intro c
  exact bit_count _

def transform (a b c : A) : A → A
  | lo (lo (lo pt)) => z
  | lo (lo (hi pt)) => a
  | lo (hi (lo pt)) => b
  | lo (hi (hi pt)) => a ⊹ b
  | hi (lo (lo pt)) => c
  | hi (lo (hi pt)) => a ⊹ c
  | hi (hi (lo pt)) => b ⊹ c
  | hi (hi (hi pt)) => a ⊹ b ⊹ c

def lookup (f : A → A) (u : A) : A :=
  if u = z then z else if u = f (vec 1) then vec 1 else
  if u = f (vec 2) then vec 2 else if u = f (vec 3) then vec 3 else
  if u = f (vec 4) then vec 4 else if u = f (vec 5) then vec 5 else
  if u = f (vec 6) then vec 6 else vec 7

def extend {n : Level} (f : V n → A) (b : A) : V (.next n) → A
  | lo i => f i
  | hi i => f i ⊹ b

theorem extend_lin {n : Level} {f : V n → A} (b : A)
    (h : ∀ x y, f (x ⊹ y) = f x ⊹ f y) :
    ∀ x y, extend f b (x ⊹ y) = extend f b x ⊹ extend f b y := by
  intro x y
  cases x <;> cases y <;> rename_i i j
  · exact h _ _
  · exact (congrArg (· ⊹ b) (h i j)).trans (assoc _ _ _)
  · change f (i ⊹ j) ⊹ b = f i ⊹ b ⊹ f j
    rw [h,assoc,assoc,comm b]
  · change f (i ⊹ j) = f i ⊹ b ⊹ (f j ⊹ b)
    rw [h,assoc,swap b, self_add,add_z]

theorem lin_transform (a b c x y : A) :
    transform a b c (x ⊹ y) = transform a b c x ⊹ transform a b c y := by
  let f : V (.next .base) → A := fun
    | lo pt => z
    | hi pt => a
  have h : ∀ i j, f (i ⊹ j) = f i ⊹ f j := by
    intro i j
    cases i <;> cases j <;> rename_i p q <;> cases p <;> cases q
    · exact (z_add z).symm
    · exact (z_add a).symm
    · exact (add_z a).symm
    · exact (self_add a).symm
  have t : ∀ i, transform a b c i = extend (extend f b) c i := by
    intro i; change V (.next (.next (.next .base))) at i
    cases i <;> rename_i p <;> cases p <;> rename_i q <;> cases q <;> rename_i r <;> cases r <;>
      first | rfl | exact (z_add _).symm | exact congrArg (· ⊹ c) (z_add b).symm
  rw [t,t x,t y]; exact extend_lin c (extend_lin b h) x y

theorem frames : ∀ a b c : A, Independent a b c →
    (∀ x, lookup (transform a b c) (transform a b c x) = x) ∧
    (∀ x, transform a b c (lookup (transform a b c) x) = x) := by
  intro a; change V (.next (.next (.next .base))) at a
  cases a <;> rename_i p <;> cases p <;> rename_i q <;> cases q <;> rename_i r <;> cases r <;> decide +kernel

def matrix (u : Frame) : GL :=
  let m := transform u.1 u.2.1 u.2.2.1
  let h := frames _ _ _ u.2.2.2.property
  ⟨m,lookup m,lin_transform _ _ _,h.1,h.2⟩

theorem independent (g : GL) : Independent (g.f (vec 1)) (g.f (vec 2)) (g.f (vec 4)) := by
  have n : ∀ x : A, x ≠ z → g.f x ≠ z := fun _ e => g.nz (k:=0) e
  have d : ∀ x y, x ≠ y → g.f x ≠ g.f y := fun _ _ e p => e (g.inj (k:=0) p)
  exact ⟨n _ (by decide),n _ (by decide),d _ _ (by decide),n _ (by decide),
    d _ _ (by decide),d _ _ (by decide),by rw [← g.lin]; exact d _ _ (by decide)⟩

def columns (g : GL) : Frame :=
  ⟨g.f (vec 1),g.f (vec 2),g.f (vec 4),(),independent g⟩

theorem reconstruct (g : GL) (x : A) : (matrix (columns g)).f x = g.f x := by
  change transform (g.f (vec 1)) (g.f (vec 2)) (g.f (vec 4)) x = g.f x
  change V (.next (.next (.next .base))) at x
  cases x with
  | lo a =>
    cases a <;> rename_i b <;> cases b <;> rename_i u <;> cases u
    · exact g.zero.symm
    · rfl
    · rfl
    · exact (g.lin (vec 1) (vec 2)).symm
  | hi a =>
    cases a <;> rename_i b <;> cases b <;> rename_i u <;> cases u
    · rfl
    · exact (g.lin (vec 1) (vec 4)).symm
    · exact (g.lin (vec 2) (vec 4)).symm
    · exact (congrArg (fun a => a ⊹ g.f (vec 4)) (g.lin (vec 1) (vec 2)).symm).trans
        (g.lin (vec 1 ⊹ vec 2) (vec 4)).symm

theorem matrix_unique (a b : Frame) (h : ∀ x, (matrix a).f x = (matrix b).f x) : a = b := by
  obtain ⟨x,y,w,⟨⟨⟩,p⟩⟩ := a
  obtain ⟨r,s,t,⟨⟨⟩,q⟩⟩ := b
  have e : x = r := h (vec 1)
  have f : y = s := h (vec 2)
  have g : w = t := h (vec 4)
  subst r; subst s; subst t; rfl

/-- Cardinality is stated for extensional maps, without equating functions by a new principle. -/
theorem order (k : Nat) : Size Frame 168 ∧
    (∀ g : Symmetry k, ∃ u : Frame, ∀ i, g.f i = (matrix u).act k i) ∧
    ∀ u v : Frame, (∀ i, (matrix u).act k i = (matrix v).act k i) → u = v := by
  refine ⟨frame_count,?_,fun u v e => matrix_unique u v (Symmetry.faithful k e)⟩
  intro g
  obtain ⟨a,h⟩ := Symmetry.rigidity k g
  refine ⟨columns a,fun i => (h i).trans ?_⟩
  clear h g
  induction k with
  | zero => exact (reconstruct a i).symm
  | succ k ih =>
    change V (.next (stage k)) at i
    cases i with
    | lo x => exact congrArg lo (ih x)
    | hi x => exact congrArg hi (ih x)

end GL
end SedenionPG32.CD
