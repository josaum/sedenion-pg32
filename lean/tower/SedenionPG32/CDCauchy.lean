import SedenionPG32.CDMetric

namespace SedenionPG32.CD

/-- Cauchy real names with an explicit modulus, in the metric |a − b| k ≤ 1.
    No bound or growth hypothesis on the sequence or its modulus. -/
structure Real where
  val : Nat → Q
  mu : Nat → Nat
  reg : ∀ k i j, mu k ≤ i → mu k ≤ j → Q.Near k (val i) (val j)

namespace Real
open Q

def acc (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | k+1 => acc f k + f (k+1)
theorem dominates (f : Nat → Nat) (i j : Nat) (h : i ≤ j) : f i ≤ acc f j := by
  induction h with
  | refl =>
    cases i with
    | zero => exact Nat.le_refl _
    | succ => exact Nat.le_add_left _ _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

def bound (x : Real) : Nat := 1 + acc (fun i => (x.val i).a.natAbs) (x.mu 1)
theorem bounded (x : Real) (i : Nat) : Bound x.bound (x.val i) := by
  let f := fun j => (x.val j).a.natAbs
  have pre : ∀ t, t ≤ x.mu 1 → Bound (acc f (x.mu 1)) (x.val t) :=
    fun t h => Nat.le_trans (finite_bound _) (Nat.mul_le_mul_right _ (dominates f _ _ h))
  cases Nat.le_total i (x.mu 1) with
  | inl h => exact Nat.le_trans (pre i h) (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  | inr h => exact near_bound (x.reg 1 i _ h (Nat.le_refl _)) (pre _ (Nat.le_refl _))

def rat (a : Q) : Real := ⟨fun _ => a,fun _ => 0,fun k _ _ _ _ => Q.refl k a⟩
def int (a : Int) : Real := rat (ofZ a)
instance instZero : Zero Real := ⟨int 0⟩
instance instOfNat : OfNat Real 1 := ⟨int 1⟩
instance instNeg : Neg Real := ⟨fun x => ⟨fun i => -x.val i,x.mu,
  fun k i j h g => (x.reg k i j h g).neg⟩⟩
instance instAdd : Add Real := ⟨fun x y => ⟨fun i => x.val i + y.val i,
  fun k => x.mu (k+k) + y.mu (k+k), fun _ i j h g =>
  (x.reg _ i j (Nat.le_trans (Nat.le_add_right _ _) h)
    (Nat.le_trans (Nat.le_add_right _ _) g)).add
  (y.reg _ i j (Nat.le_trans (Nat.le_add_left _ _) h)
    (Nat.le_trans (Nat.le_add_left _ _) g))⟩⟩
instance instMul : Mul Real := ⟨fun x y => ⟨fun i => x.val i * y.val i,
  fun k => x.mu ((k+k)*y.bound) + y.mu ((k+k)*x.bound),fun _ i j h g =>
  product_near (x.reg _ i j (Nat.le_trans (Nat.le_add_right _ _) h)
    (Nat.le_trans (Nat.le_add_right _ _) g))
  (y.reg _ i j (Nat.le_trans (Nat.le_add_left _ _) h)
    (Nat.le_trans (Nat.le_add_left _ _) g)) (y.bounded i) (x.bounded j)⟩⟩

def Approx (k : Nat) (x y : Real) := ∃ n, ∀ i, n ≤ i → Near k (x.val i) (y.val i)
def Same (x y : Real) := ∀ k, Approx k x y
infix:50 " ≈ᵣ " => SedenionPG32.CD.Real.Same
def Apart (x : Real) := ∃ k n, ∀ i, n ≤ i → ¬Small k (x.val i)

variable {x y z u : Real} {k : Nat}

theorem reflexive (x : Real) : x ≈ᵣ x := fun _ => ⟨0,fun _ _ => Q.refl _ _⟩
theorem Approx.symm (p : Approx k x y) : Approx k y x := by
  obtain ⟨n,h⟩ := p
  exact ⟨n,fun i e => (h i e).symm⟩
theorem Approx.chain (p : Approx (k+k) x y) (q : Approx (k+k) y z) : Approx k x z := by
  obtain ⟨n,h⟩ := p
  obtain ⟨m,g⟩ := q
  exact ⟨n+m,fun i e => triangle (h i (Nat.le_trans (Nat.le_add_right _ _) e))
    (g i (Nat.le_trans (Nat.le_add_left _ _) e))⟩
theorem Same.symm (h : x ≈ᵣ y) : y ≈ᵣ x := fun _ => (h _).symm
theorem Same.trans (h : x ≈ᵣ y) (g : y ≈ᵣ z) : x ≈ᵣ z := fun _ => (h _).chain (g _)

theorem Same.neg (h : x ≈ᵣ y) : -x ≈ᵣ -y := by
  intro k
  obtain ⟨n,p⟩ := h k; exact ⟨n,fun i e => (p i e).neg⟩

theorem Same.add (h : x ≈ᵣ y) (g : z ≈ᵣ u) : x+z ≈ᵣ y+u := by
  intro k
  obtain ⟨n,p⟩ := h (k+k); obtain ⟨m,q⟩ := g (k+k)
  exact ⟨n+m,fun i e => (p i (Nat.le_trans (Nat.le_add_right _ _) e)).add
    (q i (Nat.le_trans (Nat.le_add_left _ _) e))⟩

theorem Same.mul (h : x ≈ᵣ y) (g : z ≈ᵣ u) : x*z ≈ᵣ y*u := by
  intro k
  obtain ⟨n,p⟩ := h ((k+k)*z.bound); obtain ⟨m,q⟩ := g ((k+k)*y.bound)
  exact ⟨n+m,fun i e => product_near (p i (Nat.le_trans (Nat.le_add_right _ _) e))
    (q i (Nat.le_trans (Nat.le_add_left _ _) e)) (z.bounded i) (y.bounded i)⟩

theorem vanishes (x : Real) : x ≈ᵣ 0 ↔ ∀ k, ∃ n, ∀ i, n ≤ i → Small k (x.val i) := by
  constructor
  · intro h k
    obtain ⟨n,p⟩ := h k; exact ⟨n,fun i e => (near_zero _ _).mp (p i e)⟩
  · intro h k
    obtain ⟨n,p⟩ := h k; exact ⟨n,fun i e => (near_zero _ _).mpr (p i e)⟩

theorem tight (h : ¬Apart x) : x ≈ᵣ 0 := by
  apply (vanishes _).mpr
  intro k
  refine ⟨x.mu (k+k),fun i e => ?_⟩
  letI : Decidable (Small k (x.val i)) := Nat.decLe _ _
  by_cases p : Small k (x.val i)
  · exact p
  · exact False.elim (h ⟨k+k,x.mu (k+k),fun j d a =>
      p ((near_zero _ _).mp (triangle (x.reg _ i j e d) ((near_zero _ _).mpr a)))⟩)

theorem Apart.nonzero (p : Apart x) : ¬(x ≈ᵣ 0) := by
  obtain ⟨k,n,h⟩ := p
  intro e; obtain ⟨m,t⟩ := (vanishes x).mp e k
  exact h (n+m) (Nat.le_add_right _ _) (t _ (Nat.le_add_left _ _))

theorem Apart.mul (p : Apart x) (q : Apart y) : Apart (x*y) := by
  obtain ⟨k,n,h⟩ := p; obtain ⟨r,m,t⟩ := q
  exact ⟨k*r,n+m,fun i e => product_large
    (h i (Nat.le_trans (Nat.le_add_right _ _) e)) (t i (Nat.le_trans (Nat.le_add_left _ _) e))⟩

theorem domain (h : ¬(x ≈ᵣ 0)) (e : x*y ≈ᵣ 0) : y ≈ᵣ 0 :=
  tight (fun q => h (tight (fun p => (p.mul q).nonzero e)))

theorem int_nonzero {a : Int} (h : a ≠ 0) : ¬(int a ≈ᵣ 0) := by
  have b : 0 < a.natAbs := by
    cases a with
    | ofNat n =>
      cases n with
      | zero => exact False.elim (h rfl)
      | succ n => exact Nat.zero_lt_succ _
    | negSucc n => exact Nat.zero_lt_succ _
  apply Apart.nonzero
  refine ⟨2,0,fun i _ e => ?_⟩
  change a.natAbs*2 ≤ 1 at e
  have t : 2 ≤ a.natAbs*2 := Nat.mul_le_mul_right 2 b
  exact Nat.not_succ_le_self 1 (Nat.le_trans t e)

theorem one_nonzero : ¬((1 : Real) ≈ᵣ 0) := int_nonzero (a:=1) (by decide)

end Real
end SedenionPG32.CD
