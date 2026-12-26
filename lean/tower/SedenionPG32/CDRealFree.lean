import SedenionPG32.CDRealProduct
namespace SedenionPG32.CD.Real
open Q
variable {n : Level} {x y : Real}

/-- Pointwise nonnegative representatives, used only for sums of squares. -/
def PositiveName (x : Real) := ∀ i, ∃ a : Nat, (x.val i).a = Int.ofNat a
theorem square_pos (x : Real) : PositiveName (x*x) :=
  fun i => ⟨_,Q.square (x.val i).a⟩

theorem PositiveName.add (u : PositiveName x) (v : PositiveName y) : PositiveName (x+y) := by
  intro i; obtain ⟨a,h⟩ := u i; obtain ⟨b,g⟩ := v i
  refine ⟨a*(y.val i).d + b*(x.val i).d,?_⟩
  change (x.val i).a*Int.ofNat (y.val i).d + (y.val i).a*Int.ofNat (x.val i).d = _
  rw [h,g]; rfl

theorem zero_part (u : PositiveName x) (v : PositiveName y) (p : x+y ≈ᵣ 0) : x ≈ᵣ 0 := by
  apply (vanishes _).mpr; intro k
  obtain ⟨m,t⟩ := (vanishes _).mp p k
  refine ⟨m,fun i e => ?_⟩
  obtain ⟨a,h⟩ := u i; obtain ⟨b,g⟩ := v i
  have f := t i e
  let d := (x.val i).d
  let r := (y.val i).d
  change ((x.val i).a*Int.ofNat r + (y.val i).a*Int.ofNat d).natAbs*k ≤ d*r at f
  rw [h,g] at f
  change (a*r + b*d)*k ≤ d*r at f
  have w := Nat.le_trans (Nat.mul_le_mul_right k (Nat.le_add_right (a*r) (b*d))) f
  rw [Z.nat_swap] at w
  unfold Small; rw [h]
  exact Z.unscale w (y.val i).pos

theorem split_sum (v : PositiveName y) (p : x*x+y ≈ᵣ 0) :
    x ≈ᵣ 0 ∧ y ≈ᵣ 0 := by
  have t := zero_part (square_pos x) v p
  exact ⟨tight (fun h => (h.mul h).nonzero t),zero_part v (square_pos x) ((addC _ _).trans p)⟩

def Silent : Coeffs n → Prop
  | [] => True
  | (_,a)::t => a ≈ᵣ 0 ∧ Silent t

theorem weight_pos (t : Coeffs n) : PositiveName (weight t) := by
  induction t with
  | nil => exact fun _ => ⟨0,rfl⟩
  | cons a t ih => exact (square_pos a.2).add ih

theorem silent_of_zero (t : Coeffs n) (h : weight t ≈ᵣ 0) : Silent t := by
  induction t with
  | nil => exact True.intro
  | cons a t ih =>
    have e := split_sum (x:=a.2) (weight_pos t) h
    exact ⟨e.1,ih e.2⟩

theorem norm_nonzero (x : Real) (t : Coeffs n) (h : ¬(x ≈ᵣ 0 ∧ Silent t)) :
    ¬(x*x + weight t ≈ᵣ 0) := by
  intro p
  obtain ⟨f,g⟩ := split_sum (x:=x) (weight_pos t) p
  exact h ⟨f,silent_of_zero t g⟩

theorem sign_congr (b : Bool) (h : x ≈ᵣ y) : sign b x ≈ᵣ sign b y := by
  cases b
  · exact h
  · exact h.neg

theorem sign_zero (b : Bool) (h : x ≈ᵣ 0) : sign b x ≈ᵣ 0 := by
  cases b
  · exact h
  · exact h.neg.trans negZ

theorem involution (b : Bool) (x : Real) : sign b (sign b x) ≈ᵣ x := by
  cases b
  · exact reflexive _
  · exact negN _

theorem unneg (h : -x ≈ᵣ 0) : x ≈ᵣ 0 := (negN _).symm.trans (h.neg.trans negZ)

theorem unstar {y : Vector n} (k : V n) (h : star y k ≈ᵣ 0) : y k ≈ᵣ 0 :=
  (involution (bar k) (y k)).symm.trans (sign_zero _ h)

theorem mix_null (b : Bool) (t : Coeffs n) {y : Vector n} (h : ∀ k, y k ≈ᵣ 0) (k : V n) :
    mix b t y k ≈ᵣ 0 := by
  induction t with
  | nil => exact reflexive _
  | cons a t ih =>
    obtain ⟨j,x⟩ := a
    have u : entry b j y k ≈ᵣ 0 := sign_zero _ (h _)
    exact ((((reflexive x).mul u).trans (mulZ x)).add ih).trans (addZ _)

theorem mix_congr (b : Bool) (t : Coeffs n) {y z : Vector n} (h : ∀ k, y k ≈ᵣ z k)
    (k : V n) : mix b t y k ≈ᵣ mix b t z k := by
  induction t with
  | nil => exact reflexive _
  | cons a t ih =>
    obtain ⟨j,x⟩ := a
    have u : entry b j y k ≈ᵣ entry b j z k := sign_congr _ (h _)
    exact ((reflexive x).mul u).add ih

theorem product_congr (b : Bool) (t : Coeffs n) {x w : Real} {y z : Vector n}
    (a : x ≈ᵣ w) (h : ∀ k, y k ≈ᵣ z k) (k : V n) :
    product b x t y k ≈ᵣ product b w t z k :=
  (a.mul (h k)).add (mix_congr b t h k)

/-- Each imaginary slot occurs at most once. Arbitrary coefficients including
    zero are admitted. No decision of equality between real numbers is needed. -/
def Free (side : Bool) (S : V n → Prop) : Prop :=
  ∀ (x : Real) (t : Coeffs n), Shape S t → ¬(x ≈ᵣ 0 ∧ Silent t) →
    ∀ y : Vector n, (∀ k, product side x t y k ≈ᵣ 0) → ∀ k, y k ≈ᵣ 0

theorem compatible_free {S : V n → Prop} (ok : Compatible S) : Free false S := by
  intro x t v d y h k
  apply domain (norm_nonzero x t d)
  have e := ((reflexive x).mul (h k)).trans (mulZ x)
  have f := (mix_null false t h k).neg.trans negZ
  exact (norm_identity ok x t v y k).symm.trans ((e.add f).trans (addZ _))

theorem side_equiv (S : V n → Prop) : Free false S ↔ Free true S := by
  constructor
  · intro p x t v d y h k
    have e : ¬(-x ≈ᵣ 0 ∧ Silent t) := fun a => d ⟨unneg a.1,a.2⟩
    apply unstar k
    apply p (-x) t v e (star y)
    intro j
    exact (conjugate x t v y j).trans ((sign_zero (bar j) (h j)).neg.trans negZ)
  · intro p x t v d y h k
    have e : ¬(-x ≈ᵣ 0 ∧ Silent t) := fun a => d ⟨unneg a.1,a.2⟩
    apply unstar k
    apply p (-x) t v e (star y)
    intro j
    apply unstar j
    apply unneg
    have a : ∀ l, star (star y) l ≈ᵣ y l := fun l => involution _ _
    exact (conjugate (-x) t v (star y) j).symm.trans
      ((product_congr false t (negN x) a j).trans (h j))

theorem obstruction {i j c : V n} (a : i ≠ z) (b : j ≠ z)
    (h : chain i j c = chain j i c) (k : V n) :
    product false 0 [(i,1),(j,1)] (fun u => int (partner Int i j c u)) k ≈ᵣ 0 := by
  apply transfer; intro m
  have v : SlotsAt m 1 [(i,1),(j,1)] [(i,1),(j,1)] :=
    .cons (of_int 1) (.cons (of_int 1) .nil)
  have g : Grid m 1 (fun u => int (partner Int i j c u)) (partner Int i j c) :=
    fun u => of_int _
  have w := at_left (x:=0) (a:=0) (of_int 0) v g k
  rw [annihilate a b h] at w
  exact ⟨1,0,Nat.zero_lt_succ _,w,zero 1⟩

theorem free_iff (side : Bool) (S : V n → Prop) : Free side S ↔ Compatible S := by
  have e : Free side S ↔ Free false S := by
    cases side
    · exact Iff.rfl
    · exact (side_equiv S).symm
  apply Iff.trans e
  refine ⟨?_,compatible_free⟩
  intro p i j a b x y d c
  by_cases h : chain i j c = chain j i c
  · have v : Shape S [(i,(1:Real)),(j,1)] := ⟨x,a,y,⟨b,d⟩,True.intro⟩
    have ne : ¬((0:Real) ≈ᵣ 0 ∧ Silent [(i,1),(j,1)]) := fun q => one_nonzero q.2.1
    exact False.elim (int_nonzero (partner_ne d c) (p 0 _ v ne _ (obstruction x y h) (i ⊹ c)))
  · revert h; cases chain i j c <;> cases chain j i c <;> decide

theorem free_cells (side : Bool) (k : Nat) (S : V (stage k) → Prop) [DecidablePred S]
    (cl : Closed S) : Free side S ↔ ∃ b : Block k, ∀ i, S i → carrier k b i :=
  (free_iff side S).trans (classification k S cl)

end SedenionPG32.CD.Real
