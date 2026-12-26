import SedenionPG32.CDRigiditySeven

set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive Passes

variable {k n m : Nat} {S : V (stage k) → Prop} [DecidablePred S]

theorem row_criterion (k : Nat) (P : V (stage k) → Prop) [DecidablePred P] :
    TwoRows k P ↔ ∀ t, Plain (row k P t) ∧ setSize (row k P t) ≤ 2 :=
  by exact rowTest _ _

theorem row_density (h : TwoRows k S) (a : Maximum S m) :
    11*setSize S + 3*singles k S ≤ 28*m :=
  by apply twoRowsDensity h a

theorem tailored_bound (h : TwoRows k S) (a : Maximum S m) (d : width k S < setSize S) :
    17*setSize S + 5*singles k S + 8 ≤ 44*m :=
  by exact sharpCount h a d

theorem critical_shape (h : TwoRows k S) (c : Core S) (a : Maximum S m)
    (d : 13*m < 10*cost S) :
    m = 3 ∧ cost S = 4 ∧ setSize S = 7 ∧ SevenCycle S :=
  by apply criticalWitness h c a d

theorem row_ratio (h : TwoRows k S) (t : Minimum S n) (a : Maximum S m) :
    3*n ≤ 4*m :=
  by exact twoRowsRatio h t a

theorem row_stability (h : TwoRows k S) (t : Minimum S n) (a : Maximum S m) :
    (13*m < 10*n → SevenCycle S) ∧ (¬SevenCycle S → 10*n ≤ 13*m) :=
  by
    constructor
    · exact detection h t a
    intro d
    exact stability h d t a

theorem row_excess (h : TwoRows k S) (t : Minimum S n) (a : Maximum S m) :
    ∃ r, Copies S r ∧ 3*r ≤ m ∧ 10*n ≤ 13*m + r :=
  by exact quantify h t a

theorem equality_iff (h : TwoRows k S) (t : Minimum S n) (a : Maximum S m) :
    3*n = 4*m ↔ ∃ r, m = 3*r ∧ Copies S r :=
  by exact exactCases h t a

theorem attained (r : Nat) :
    TwoRows (2+r) (demand r) ∧ Minimum (demand r) (4*2^r) ∧ Maximum (demand r) (3*2^r) :=
  ⟨demandThin r,gap r⟩

theorem spanning_iff (h : TwoRows k S) (t : Minimum S n) (a : Maximum S m) :
    3*n = 4*m ↔ ∃ r, Spanning S r :=
  by exact spanningIff h t a

end SedenionPG32.CD.Ratio
