import SedenionPG32.CDInverse
import SedenionPG32.CDShape

namespace SedenionPG32.CD.Real
open V Q
variable {n : Level}
abbrev Vector (n : Level) := Vec n Real
abbrev Coeffs (n : Level) := Terms n Real

def sign (b : Bool) (x : Real) : Real := if b then -x else x
def star (y : Vector n) (k : V n) := sign (bar k) (y k)
def entry (right : Bool) (i : V n) (y : Vector n) (k : V n) :=
  sign (if right then s (i ⊹ k) i else s i (i ⊹ k)) (y (i ⊹ k))

def weight : Coeffs n → Real
  | [] => 0
  | (_,x)::t => x*x + weight t

def mix (r : Bool) : Coeffs n → Vector n → V n → Real
  | [], _, _ => 0
  | (i,x)::t, y, k => x * entry r i y k + mix r t y k

/-- false multiplies y on the left by the cell element. true multiplies y on the right. -/
def product (side : Bool) (a : Real) (t : Coeffs n) (y : Vector n) (k : V n) :=
  a*y k + mix side t y k

abbrev At (i d : Nat) (x : Real) (a : Int) := Rep (x.val i) d a
def Grid (i d : Nat) (y : Vector n) (Y : Vec n Int) := ∀ k, At i d (y k) (Y k)
inductive SlotsAt (i d : Nat) : Coeffs n → Terms n Int → Prop
  | nil : SlotsAt i d [] []
  | cons {j : V n} {x a t T} : At i d x a → SlotsAt i d t T →
      SlotsAt i d ((j,x)::t) ((j,a)::T)

variable {i d e : Nat} {t : Coeffs n} {T : Terms n Int}
  {x : Real} {a : Int} {y : Vector n} {Y : Vec n Int}

theorem SlotsAt.grow (h : SlotsAt i d t T) (m : Nat) :
    ∃ U, SlotsAt i (d*m) t U := by
  induction h with
  | nil => exact ⟨_,.nil⟩
  | cons p _ ih =>
    obtain ⟨_,g⟩ := ih; exact ⟨_,.cons (p.scale m) g⟩

theorem slots (t : Coeffs n) (i : Nat) : ∃ d T, 0 < d ∧ SlotsAt i d t T := by
  induction t with
  | nil => exact ⟨1,[],Nat.zero_lt_succ _,.nil⟩
  | cons v t ih =>
    obtain ⟨j,x⟩ := v
    obtain ⟨d,T,p,h⟩ := ih
    obtain ⟨U,u⟩ := h.grow (x.val i).d
    have b := (own (x.val i)).scale d
    rw [Nat.mul_comm (x.val i).d] at b
    exact ⟨_,_,Nat.mul_pos p (x.val i).pos,.cons b u⟩

theorem coordinates (x : Real) (t : Coeffs n) (i : Nat) :
    ∃ d a T, 0 < d ∧ At i d x a ∧ SlotsAt i d t T := by
  obtain ⟨d,T,p,h⟩ := slots t i
  obtain ⟨U,u⟩ := h.grow (x.val i).d
  have b := (own (x.val i)).scale d
  rw [Nat.mul_comm (x.val i).d] at b
  exact ⟨_,_,_,Nat.mul_pos p (x.val i).pos,b,u⟩

def join (f g : Vec n Int) : Vec (.next n) Int
  | lo j => f j
  | hi j => g j

theorem grid (y : Vector n) (i : Nat) : ∃ e Y, 0 < e ∧ Grid i e y Y := by
  induction n with
  | base =>
    exact ⟨_,fun k => (y k |>.val i).a,(y pt |>.val i).pos,fun k => by cases k; exact own _⟩
  | next l ih =>
    obtain ⟨d,f,p,h⟩ := ih (fun j => y (lo j))
    obtain ⟨e,g,q,u⟩ := ih (fun j => y (hi j))
    refine ⟨_,join (fun j => f j * Int.ofNat e) (fun j => g j * Int.ofNat d),Nat.mul_pos p q,?_⟩
    intro k; cases k with
    | lo j => exact (h j).scale e
    | hi j => rw [Nat.mul_comm]; exact (u j).scale d

theorem SlotsAt.shape (h : SlotsAt i d t T) (S : V n → Prop) (u : Shape S t) : Shape S T := by
  induction h generalizing S with
  | nil => exact True.intro
  | cons _ _ ih => exact ⟨u.1,u.2.1,ih _ u.2.2⟩

theorem sign_at (h : At i d x a) (b : Bool) : At i d (sign b x) (phase b a) := by
  cases b
  · exact h
  · exact h.neg

theorem Grid.starred (h : Grid i e y Y) : Grid i e (star y) (CD.star Y) :=
  fun k => sign_at (h k) (bar k)

theorem SlotsAt.weight (h : SlotsAt i d t T) : At i (d*d) (Real.weight t) (CD.weight T) := by
  induction h with
  | nil => exact zero _
  | cons p _ ih => exact (p.mul p).add ih

theorem SlotsAt.left (h : SlotsAt i d t T) (v : Grid i e y Y) :
    Grid i (d*e) (mix false t y) (CD.mix T Y) := by
  induction h with
  | nil => exact fun _ => zero _
  | @cons j x a t T p _ ih =>
    intro k; exact (p.mul (sign_at (v (j ⊹ k)) (s j (j ⊹ k)))).add (ih k)

theorem SlotsAt.right (h : SlotsAt i d t T) (v : Grid i e y Y) :
    Grid i (d*e) (mix true t y) (CD.rightMix T Y) := by
  induction h with
  | nil => exact fun _ => zero _
  | @cons j x a t T p _ ih =>
    intro k; exact (p.mul (sign_at (v (j ⊹ k)) (s (j ⊹ k) j))).add (ih k)

theorem at_left (a0 : At i d x a) (h : SlotsAt i d t T) (v : Grid i e y Y) :
    Grid i (d*e) (product false x t y) (CD.product a T Y) :=
  fun k => (a0.mul (v k)).add (h.left v k)

theorem at_right (a0 : At i d x a) (h : SlotsAt i d t T) (v : Grid i e y Y) :
    Grid i (d*e) (product true x t y) (CD.rightProduct a T Y) :=
  fun k => (a0.mul (v k)).add (h.right v k)

theorem norm_identity {S : V n → Prop} (ok : Compatible S)
    (x : Real) (t : Coeffs n) (v : Shape S t) (y : Vector n) (k : V n) :
    x * product false x t y k + -mix false t (product false x t y) k ≈ᵣ
    (x*x + weight t) * y k := by
  apply transfer; intro i
  obtain ⟨d,a,T,p,b,h⟩ := coordinates x t i
  obtain ⟨e,Y,q,g⟩ := grid y i
  have u := at_left b h g
  have w := (b.mul (u k)).add (h.left u k).neg
  have r := ((b.mul b).add h.weight).mul (g k)
  rw [Z.nat_mul_assoc,← Slots.norm_identity S ok a T (h.shape S v) Y k] at r
  exact ⟨_,_,Nat.mul_pos p (Nat.mul_pos p q),w,r⟩

theorem conjugate {S : V n → Prop} (x : Real) (t : Coeffs n) (v : Shape S t)
    (y : Vector n) (k : V n) :
    product false (-x) t (star y) k ≈ᵣ -star (product true x t y) k := by
  apply transfer; intro i
  obtain ⟨d,a,T,p,b,h⟩ := coordinates x t i
  obtain ⟨e,Y,q,g⟩ := grid y i
  have w := at_left (x:=-x) b.neg h g.starred k
  have r := ((at_right b h g).starred k).neg
  rw [Slots.star_right S a T (h.shape S v) Y k] at w
  exact ⟨_,_,Nat.mul_pos p q,w,r⟩

end SedenionPG32.CD.Real
