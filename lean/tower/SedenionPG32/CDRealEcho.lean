import SedenionPG32.SparsePasses
import SedenionPG32.CDDenseProduct
namespace SedenionPG32.CD.Real
open V Q
variable {n m : Level} {i d e l : Nat}

def dot (x y : Vector n) := total (fun j => x j * y j)
def distSq (x y : Vector n) :=
  dot (fun j => x j + -y j) (fun j => x j + -y j)
abbrev Bank (n m : Level) := V n → Vector m
def feature (h : Vector m) (bank : Bank n m) (a : V n) := dot h (bank a)
def emit (bank : Bank n m) (r : Real) (t : Coeffs n) (p : V n) (j : V m) :=
  product true r t (fun a => bank a j) p
def pressure (h : Vector m) (bank : Bank n m) (r : Real) (t : Coeffs n) (p : V n) :=
  dot h (emit bank r t p)

variable {x y : Vector n} {X Y : Vec n Int}

theorem Grid.sum (p : Grid i d x X) : At i d (total x) (Sparse.total X) := by
  induction n with
  | base => exact p pt
  | next l ih =>
    exact (ih (x:=fun j => x (lo j)) (X:=fun j => X (lo j)) (fun j => p (lo j))).add
      (ih (x:=fun j => x (hi j)) (X:=fun j => X (hi j)) (fun j => p (hi j)))

theorem Grid.dot (p : Grid i d x X) (q : Grid i e y Y) :
    At i (d*e) (Real.dot x y) (Sparse.dot X Y) :=
  Grid.sum (x:=fun j => x j*y j) (X:=fun j => X j*Y j) (fun j => (p j).mul (q j))

theorem Grid.dist (p : Grid i d x X) (q : Grid i d y Y) :
    At i (d*d) (distSq x y) (Sparse.distSq X Y) := by
  have u : Grid i d (fun j => x j + -y j) (Sparse.delta X Y) :=
    fun j => (p j).add (q j).neg
  exact u.dot u

theorem Grid.scale (h : Grid i d x X) (e : Nat) :
    Grid i (d*e) x (fun j => X j * Int.ofNat e) := fun j => (h j).scale e

theorem pairGrid (x y : Vector n) (i : Nat) :
    ∃ d X Y, 0 < d ∧ Grid i d x X ∧ Grid i d y Y := by
  obtain ⟨d,X,p,h⟩ := grid x i
  obtain ⟨e,Y,q,g⟩ := grid y i
  have a := g.scale d
  rw [Nat.mul_comm e d] at a
  exact ⟨_,_,_,Nat.mul_pos p q,h.scale e,a⟩

def BanksAt (i d : Nat) (a : Bank n m) (b : Sparse.Bank n m Int) :=
  ∀ j, Grid i d (a j) (b j)

theorem bankGrid (a : Bank n m) (i : Nat) : ∃ d b, 0 < d ∧ BanksAt i d a b := by
  induction n with
  | base =>
    obtain ⟨d,b,p,h⟩ := grid (a pt) i
    exact ⟨d,fun _ => b,p,fun j => by cases j; exact h⟩
  | next n ih =>
    obtain ⟨d,b,p,h⟩ := ih (fun j => a (lo j))
    obtain ⟨e,c,q,g⟩ := ih (fun j => a (hi j))
    let B : Sparse.Bank (.next n) m Int := fun
      | lo j,k => b j k * Int.ofNat e
      | hi j,k => c j k * Int.ofNat d
    refine ⟨_,B,Nat.mul_pos p q,fun j => ?_⟩
    cases j with
    | lo j => exact (h j).scale e
    | hi j => rw [Nat.mul_comm d e]; exact (g j).scale d

variable {a : Bank n m} {A : Sparse.Bank n m Int} {h g : Vector m} {H G : Vec m Int}
  {r : Real} {R : Int} {t : Coeffs n} {T : Terms n Int}

theorem BanksAt.feature (b : BanksAt i e a A) (p : Grid i l h H) :
    Grid i (l*e) (Real.feature h a) (Sparse.feature H A) := fun j => p.dot (b j)

theorem BanksAt.pressure (b : BanksAt i e a A) (p : Grid i l h H)
    (u : At i d r R) (w : SlotsAt i d t T) :
    Grid i (l*(d*e)) (Real.pressure h a r t) (Sparse.pressure H A R T) := by
  intro j
  have z : Grid i (d*e) (emit a r t j) (Sparse.emit A R T j) :=
    fun k => at_right u w (y:=fun s => a s k) (Y:=fun s => A s k) (fun s => b s k) j
  exact p.dot z

theorem pressure_product (h : Vector m) (a : Bank n m) (r : Real) (t : Coeffs n) (j : V n) :
    pressure h a r t j ≈ᵣ product true r t (feature h a) j := by
  apply transfer; intro i
  obtain ⟨l,H,p,u⟩ := grid h i
  obtain ⟨e,A,q,v⟩ := bankGrid a i
  obtain ⟨d,R,T,f,w,b⟩ := coordinates r t i
  have s := v.pressure u w b j
  have y := at_right w b (v.feature u) j
  rw [Sparse.pressureProduct,← Z.nat_mul_assoc l d,Z.nat_swap l d e,Nat.mul_comm (l*e) d] at s
  exact ⟨_,_,Nat.mul_pos f (Nat.mul_pos p q),s,y⟩

theorem SlotsAt.part {t : Coeffs (.next n)} {T : Terms (.next n) Int}
    (w : SlotsAt i d t T) (b : Bool) : SlotsAt i d (Sparse.part b t) (Sparse.part b T) := by
  induction w with
  | nil => exact .nil
  | @cons j x a t T h p ih =>
    rw [Sparse.part,Sparse.part]
    by_cases q : Sparse.high j = b
    · rw [ite_eq_left q,ite_eq_left q]; exact .cons h ih
    · rw [ite_eq_right q,ite_eq_right q]; exact ih

theorem recombine (h : Vector m) (a : Bank (.next n) m) (r : Real) (t : Coeffs (.next n))
    (j : V (.next n)) :
    pressure h a r t j ≈ᵣ
      pressure h a r (Sparse.part false t) j + pressure h a 0 (Sparse.part true t) j := by
  apply transfer; intro i
  obtain ⟨l,H,p,u⟩ := grid h i
  obtain ⟨e,A,q,v⟩ := bankGrid a i
  obtain ⟨d,R,T,f,w,b⟩ := coordinates r t i
  have s := v.pressure u w b j
  rw [Sparse.recombine] at s
  exact ⟨_,_,Nat.mul_pos p (Nat.mul_pos f q),s,
    (v.pressure u w (b.part false) j).add (v.pressure (r:=0) u (zero _) (b.part true) j)⟩

/-- The pair of physical readouts uses one common finite linear response and bank.
    No nonvanishing or pair-compatibility assumption is imposed on the multiplier. -/
theorem joint_scale (h g : Vector m) (a : Bank (stage 1) m) (r : Real) (t : Coeffs (stage 1))
    {S : V (stage 1) → Prop} (s : Shape S t) :
    distSq (pressure h a r (Sparse.part false t)) (pressure g a r (Sparse.part false t)) +
    distSq (pressure h a 0 (Sparse.part true t)) (pressure g a 0 (Sparse.part true t)) ≈ᵣ
    (r*r + weight t) * distSq (feature h a) (feature g a) := by
  apply transfer; intro i
  obtain ⟨l,H,G,p,u,y⟩ := pairGrid h g i
  obtain ⟨e,A,q,v⟩ := bankGrid a i
  obtain ⟨d,R,T,f,w,b⟩ := coordinates r t i
  have n0 : At i d 0 0 := zero d
  have first := (v.pressure u w (b.part false)).dist (v.pressure y w (b.part false))
  have second := (v.pressure u n0 (b.part true)).dist (v.pressure y n0 (b.part true))
  have both := first.add second
  have out := ((w.mul w).add b.weight).mul ((v.feature u).dist (v.feature y))
  have t0 : l*(d*e) = d*(l*e) := by
    rw [← Z.nat_mul_assoc,Nat.mul_comm l d,Z.nat_mul_assoc]
  rw [Sparse.jointScale H G A R T S (b.shape S s),t0,Q.mul4 d (l*e) d (l*e)] at both
  have pos := Nat.mul_pos p q
  exact ⟨_,_,Nat.mul_pos (Nat.mul_pos f f) (Nat.mul_pos pos pos),both,out⟩

theorem every_sedenion (x : Vector (stage 1)) :
    ∃ t : Coeffs (stage 1), Shape (fun _ => True) t ∧ ∀ i, realize (x z) t i ≈ᵣ x i :=
  expansion (fun _ => True) x (fun _ _ h => False.elim (h True.intro))

end SedenionPG32.CD.Real
