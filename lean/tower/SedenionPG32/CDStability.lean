import SedenionPG32.CDCopies

/- Quantitative stability. A unit of excess above 13/10, in integer
   units of 10 theta minus 13 alpha, requires an entire induced heptagon.
   All copies extracted simultaneously have no edges between them. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive Passes

variable {k n m : Nat} {S : V (stage k) → Prop} [DecidablePred S]

def Certificate (S : V (stage k) → Prop) [DecidablePred S] :=
  ∃ v r, Packed S v ∧ Copies S r ∧ 3*r ≤ v ∧ 10*cost S ≤ 13*v + r

theorem combineCert {P Q : V (stage k) → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ i, S i ↔ P i ∨ Q i) (d : Separated P Q)
    (x : Certificate P) (y : Certificate Q) : Certificate S := by
  obtain ⟨v,r,p,u,e,g⟩ := x
  obtain ⟨w,s,q,t,f,l⟩ := y
  have a := (leastCost S).2 _ (uniteCover (leastCost P).1 (leastCost Q).1 (fun i => (h i).mp))
  refine ⟨v+w,r+s,separatedPack h d p q,joinCopies h d u t,?_,?_⟩
  · rw [Nat.mul_add]; exact Nat.add_le_add e f
  apply Nat.le_trans (Nat.mul_le_mul_left 10 a)
  rw [Nat.mul_add,Nat.mul_add,Nat.add_add_add_comm (13*v)]
  exact Nat.add_le_add g l

theorem localCert (h : TwoRows k S) (c : Core S) : Certificate S := by
  obtain ⟨v,a⟩ := peak (S:=S) (p:=cost S) (fun _ q => weak q (leastCost S).1)
  by_cases b : 13*v < 10*cost S
  · obtain ⟨i,j,_,u⟩ := criticalWitness h c a b
    subst v
    refine ⟨3,1,a.1,oneCopy u,by decide,?_⟩
    rw [j]; decide
  exact ⟨v,0,a.1,noCopies S,Nat.zero_le _,Nat.le_of_not_lt b⟩

theorem certify (n : Nat) (size : setSize S ≤ n) (h : TwoRows k S) : Certificate S := by
  induction n generalizing S with
  | zero =>
    have e : ¬∃ i, S i := by
      rintro ⟨i,g⟩; exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (oneLess g) size)
    refine ⟨0,0,vac S,noCopies S,Nat.zero_le _,?_⟩
    rw [noPoint e]; exact Nat.zero_le _
  | succ n ih =>
    have step (T : V (stage k) → Prop) [DecidablePred T] (d : ∀ i, T i → S i)
        (u : setSize T < setSize S) : Certificate T :=
      ih (Nat.le_of_succ_le_succ (Nat.le_trans u size)) (twoRowsSub h d)
    by_cases e : ∃ x, S x ∧ ¬Single S x
    · obtain ⟨x,v,w⟩ := e
      have sub : ∀ i, minus S x i → S i := fun _ u => u.1
      obtain ⟨m,r,t,z0,l,p⟩ := step _ sub (oneLess v)
      exact ⟨m,r,packedSub sub t,copiesSub sub z0,l,
        Nat.le_trans (Nat.mul_le_mul_left 10 (Nat.le_of_not_lt w)) p⟩
    have one (i) (v : S i) : Single S i := by
      by_cases t : Single S i
      · exact t
      exact False.elim (e ⟨i,v,t⟩)
    have p := twoRowsPlain h
    have b := twoRowsGraph h
    by_cases t : ∃ x y, Double S x y
    · obtain ⟨x,y,w⟩ := t
      obtain ⟨U,W,d,f,g,r,l,m⟩ := splitCritical p b one x y w
      exact combineCert g r (step U (fun i j => (g i).mpr (.inl j)) l)
        (step W (fun i j => (g i).mpr (.inr j)) m)
    exact localCert h
      ⟨one,fun i j u => t ⟨i,j,u⟩,Nat.le_of_not_lt (fun u => t (exposeTwo p b u))⟩

theorem quantify (h : TwoRows k S) (t : Minimum S n) (a : Maximum S m) :
    ∃ r, Copies S r ∧ 3*r ≤ m ∧ 10*n ≤ 13*m + r := by
  obtain ⟨v,r,q,u,b,g⟩ := certify _ (Nat.le_refl _) h
  have d := a.2 _ q
  exact ⟨r,u,Nat.le_trans b d,Nat.le_trans (Nat.mul_le_mul_left 10 (t.2 _ (leastCost S).1))
    (Nat.le_trans g (Nat.add_le_add_right (Nat.mul_le_mul_left 13 d) r))⟩

theorem fullCharge {r : Nat} (e : 3*n = 4*m) (p : 3*r ≤ m) (b : 10*n ≤ 13*m + r) :
    m = 3*r := by
  have g := Nat.mul_le_mul_left 3 b
  rw [Nat.mul_add,← Z.nat_mul_assoc,← Z.nat_mul_assoc] at g
  have s : (39+1)*m ≤ 39*m+3*r := by
    have x := congrArg (fun a => 10*a) e
    change 10*(3*n) = 10*(4*m) at x
    rw [← Z.nat_mul_assoc,← Z.nat_mul_assoc] at x
    exact Nat.le_trans (Nat.le_of_eq x.symm) g
  rw [Z.nat_add_mul,Nat.one_mul] at s
  exact Nat.le_antisymm (cutLeft s) p

theorem exactCases (h : TwoRows k S) (t : Minimum S n) (a : Maximum S m) :
    3*n = 4*m ↔ ∃ r, m = 3*r ∧ Copies S r := by
  constructor
  · intro e
    obtain ⟨r,q,v,g⟩ := quantify h t a
    exact ⟨r,fullCharge e v g,q⟩
  rintro ⟨r,e,q⟩
  apply Nat.le_antisymm (twoRowsRatio h t a)
  rw [e,← Z.nat_mul_assoc]
  have u := Nat.mul_le_mul_left 3 (copiesLower (twoRowsPlain h) q t.1)
  rw [← Z.nat_mul_assoc] at u
  exact u

end SedenionPG32.CD.Ratio
