import SedenionPG32.SparseSeed

namespace SedenionPG32.CD.Sparse
open V
variable {n : Level} {k : Nat}

/-- One old support on one side, or a shared imaginary direction. -/
abbrev Body (k : Nat) (X : Type) := X ⊕ (X ⊕ Direction k)
/-- Generator alone, or a body with the generator bit off or on. -/
abbrev Layer (k : Nat) (X : Type) := Unit ⊕ (Body k X ⊕ Body k X)
def Code : Nat → Type
  | 0 => Direction 4
  | k+1 => Layer k (Code k)

def blank (_ : V n) : Prop := False
def one (u : Direction k) (i : V (stage k)) := i = u.val

def place (A B : V n → Prop) (g : Bool) : V (.next n) → Prop
  | lo i => A i
  | hi i => if i = z then g = true else B i

variable {X : Type}
def leftSet (f : X → V (stage k) → Prop) : Body k X → V (stage k) → Prop
  | .inl c => f c
  | .inr (.inl _) => blank
  | .inr (.inr u) => one u
def rightSet (f : X → V (stage k) → Prop) : Body k X → V (stage k) → Prop
  | .inl _ => blank
  | .inr (.inl c) => f c
  | .inr (.inr u) => one u
def layer (f : X → V (stage k) → Prop) : Layer k X → V (.next (stage k)) → Prop
  | .inl _ => place blank blank true
  | .inr (.inl q) => place (leftSet f q) (rightSet f q) false
  | .inr (.inr q) => place (leftSet f q) (rightSet f q) true

def axes : (k : Nat) → Code k → V (stage k) → Prop
  | 0 => seed
  | k+1 => layer (axes k)

theorem generator (A B : V n → Prop) (g : Bool) :
    place A B g (hi z) ↔ g = true := by rw [place,ite_eq_left rfl]

theorem agrees {A B : V n → Prop} {T : V (.next n) → Prop} {g : Bool}
    (a : Same (lower T) A) (b : Same (upperPart T) B) (e : T (hi z) ↔ g = true) :
    Same T (place A B g) := by
  intro i di
  cases i with
  | lo j => exact a j (fun h => di (congrArg lo h))
  | hi j =>
    by_cases h : j = z
    · subst j; exact e.trans (generator _ _ _).symm
    · rw [place, ite_eq_right h]; exact b j h

theorem dissect {A B C D : V n → Prop} {g t : Bool}
    (h : Same (place A B g) (place C D t)) :
    Same A C ∧ Same B D ∧ g = t := by
  refine ⟨fun i di => h (lo i) (lo_ne di),?_,?_⟩
  · intro i di
    have e := h (hi i) (hi_ne _)
    rw [place,place,ite_eq_right di,ite_eq_right di] at e
    exact e
  · have e := (generator A B g).symm.trans
      ((h (hi z) (hi_ne _)).trans (generator C D t))
    cases g <;> cases t <;> first | rfl | exact False.elim (by cases e.mp rfl) | exact False.elim (by cases e.mpr rfl)

/-- Transferring compatibility never needs equality of predicates. -/
theorem transfer {S T : V n → Prop} (h : Same S T) (ok : Compatible T) :
    Compatible S :=
  fun i j a b x y d => ok i j ((h i x).mp a) ((h j y).mp b) x y d

theorem placeOK {A B : V (stage k) → Prop} {g : Bool}
    (a : Compatible A) (b : Compatible B) (c : MatchPair A B) :
    Compatible (place A B g) := by
  have top : Same (upperPart (place A B g)) B := by
    intro i di
    unfold upperPart
    rw [place,ite_eq_right di]
  exact (split _).mpr ⟨a,transfer top b,fun i j x y u v => c i j x ((top j v).mp y) u v⟩

theorem blankOK : Compatible (@blank n) := fun _ _ a => False.elim a

theorem singletonOK (u : Direction k) : Compatible (one u) :=
  fun _ _ a b _ _ d => False.elim (d (Eq.trans a (Eq.symm b)))

theorem bodyActive (f : X → V (stage k) → Prop) (act : ∀ x, Active (f x))
    (q : Body k X) : Active (leftSet f q) ∨ Active (rightSet f q) := by
  rcases q with a|b|u
  · exact .inl (act a)
  · exact .inr (act b)
  · exact .inl ⟨u.val,rfl,u.property⟩

theorem bodyOK (f : X → V (stage k) → Prop) (ok : ∀ x, Compatible (f x))
    (q : Body k X) (g : Bool) :
    Compatible (place (leftSet f q) (rightSet f q) g) := by
  rcases q with a|b|u
  · exact placeOK (ok a) blankOK (fun _ _ _ h => False.elim h)
  · exact placeOK blankOK (ok b) (fun _ _ h => False.elim h)
  · exact placeOK (singletonOK u) (singletonOK u)
      (fun _ _ x y _ _ => Eq.trans x (Eq.symm y))

theorem bodyPresent (f : X → V (stage k) → Prop) (act : ∀ x, Active (f x))
    (q : Body k X) (g : Bool) :
    Active (place (leftSet f q) (rightSet f q) g) := by
  rcases bodyActive f act q with ⟨i,x,d⟩|⟨j,y,e⟩
  · exact ⟨lo i,x,lo_ne d⟩
  · exact ⟨hi j,by rw [place,ite_eq_right e]; exact y,hi_ne _⟩

theorem codeSound (k : Nat) (c : Code k) : Active (axes k c) ∧ Compatible (axes k c) := by
  induction k with
  | zero =>
    exact ⟨seedActive c,compatible_mono (fun _ _ => True.intro) octonions⟩
  | succ k ih =>
    change Layer k (Code k) at c
    rcases c with _|q|q
    · exact ⟨⟨hi z,(generator (@blank (stage k)) blank true).mpr rfl,hi_ne _⟩,
        placeOK blankOK blankOK (fun _ _ h => False.elim h)⟩
    · exact ⟨bodyPresent _ (fun x => (ih x).1) q false, bodyOK _ (fun x => (ih x).2) q false⟩
    · exact ⟨bodyPresent _ (fun x => (ih x).1) q true, bodyOK _ (fun x => (ih x).2) q true⟩

end SedenionPG32.CD.Sparse
