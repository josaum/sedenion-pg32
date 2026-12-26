import SedenionPG32.CDBothSides
import SedenionPG32.CDCensus

/- Ambient freedom for arbitrary imaginary coordinate supports.
   No closure hypothesis. Index 0 is a separate scalar. -/
namespace SedenionPG32.CD.Sparse
open V
variable {n : Level}

theorem flipSigns : ∀ c x u v w : Bool,
    ((c ^^ u) ^^ ((!x) ^^ (true ^^ x ^^ v ^^ w))) = (c ^^ v ^^ (u ^^ w)) := by
  decide

/-- On lower columns the change of chain sign is independent of the ordering. -/
theorem upperChain (i j c : V n) (di : i ≠ z) :
    chain (hi i) (hi j) (lo c) =
      (bar c ^^ bar (i ⊹ (j ⊹ c)) ^^ chain i j c) := by
  change ((bar c ^^ s j c) ^^ ((!bar (j ⊹ c)) ^^ s (j ⊹ c) i)) = _
  rw [reverse i (j ⊹ c),imag di]
  exact flipSigns _ _ _ _ _

theorem cancelSign : ∀ t a b : Bool, (t ^^ a) = !(t ^^ b) ↔ a = !b := by decide

theorem upperAnti {i j : V n} (di : i ≠ z) (dj : j ≠ z) :
    Anti (hi i) (hi j) ↔ Anti i j := by
  have link : ∀ c, chain (hi i) (hi j) (lo c) = !(chain (hi j) (hi i) (lo c)) ↔
      chain i j c = !(chain j i c) := by
    intro c
    rw [upperChain i j c di,upperChain j i c dj,swap j i c]
    exact cancelSign _ _ _
  exact ⟨fun h c => (link c).mp (h (lo c)),
    fun h => test_low (fun c => (link c).mpr (h c))⟩

def lower (S : V (.next n) → Prop) (a : V n) := S (lo a)
def upperPart (S : V (.next n) → Prop) (a : V n) := S (hi a)
def MatchPair (A B : V n → Prop) :=
  ∀ i j, A i → B j → i ≠ z → j ≠ z → i = j

/-- The new generator hi z is unrestricted. The two old-index supports
    must each be compatible. If both are active, they are equal singletons. -/
theorem split {k : Nat} (S : V (.next (stage k)) → Prop) :
    Compatible S ↔ Compatible (lower S) ∧ Compatible (upperPart S) ∧
      MatchPair (lower S) (upperPart S) := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro i j a b x y d
      exact anti_lift.mp (h (lo i) (lo j) a b (lo_ne x) (lo_ne y) (fun e => d (lo.inj e)))
    · intro i j a b x y d
      exact (upperAnti x y).mp (h (hi i) (hi j) a b (hi_ne _) (hi_ne _) (fun e => d (hi.inj e)))
    · intro i j a b x y
      exact (mixed_rigidity x y).mp (h (lo i) (hi j) a b (lo_ne x) (hi_ne _) (by intro e; cases e))
  · intro part
    obtain ⟨low,top,cap⟩ := part
    have mixOK : ∀ i j, S (lo i) → S (hi j) → i ≠ z → Anti (lo i) (hi j) := by
      intro i j a b d
      by_cases t : j = z
      · subst j; exact vertical_base d
      · exact (mixed_rigidity d t).mpr (cap i j a b d t)
    intro i j a b x y d
    cases i with
    | lo i =>
      cases j with
      | lo j =>
        exact anti_lift.mpr (low i j a b (fun h => x (congrArg lo h))
          (fun h => y (congrArg lo h)) (fun h => d (congrArg lo h)))
      | hi j => exact mixOK i j a b (fun h => x (congrArg lo h))
    | hi i =>
      cases j with
      | lo j => exact (mixOK j i b a (fun h => y (congrArg lo h))).symm
      | hi j =>
        have q : i ≠ j := fun h => d (congrArg hi h)
        by_cases u : i = z
        · subst i; exact vertical_top (Ne.symm q)
        by_cases v : j = z
        · subst j; exact (vertical_top q).symm
        exact (upperAnti u v).mpr (top i j a b u v q)

/-- The same condition decides freedom in the full ambient algebra over every
    scalar instance admitted by the uploaded theory. -/
theorem freeSplit (R : Type) [Scalar R] {k : Nat} (S : V (.next (stage k)) → Prop) :
    (Free R S ∧ RightFree R S) ↔
    Free R (lower S) ∧ Free R (upperPart S) ∧ MatchPair (lower S) (upperPart S) := by
  constructor
  · intro f
    obtain ⟨u,v,w⟩ := (split S).mp ((free_iff R S).mp f.1)
    exact ⟨free_of_compatible u,free_of_compatible v,w⟩
  · intro q
    exact both_sides ((split S).mpr ⟨(free_iff R _).mp q.1,
      (free_iff R _).mp q.2.1,q.2.2⟩)

end SedenionPG32.CD.Sparse
