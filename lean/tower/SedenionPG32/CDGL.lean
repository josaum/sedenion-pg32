import SedenionPG32.CDCensus

namespace SedenionPG32.CD
open V
abbrev A := V (stage 0)

/-- In characteristic two preservation of XOR is linearity. -/
structure GL where
  f : A → A
  r : A → A
  lin : ∀ x y, f (x ⊹ y) = f x ⊹ f y
  back : ∀ x, r (f x) = x
  forth : ∀ x, f (r x) = x

namespace GL
def unit : GL := ⟨id,id,fun _ _ => rfl,fun _ => rfl,fun _ => rfl⟩
def comp (g h : GL) : GL :=
  ⟨fun x => g.f (h.f x),fun x => h.r (g.r x),
   fun x y => by rw [h.lin,g.lin], fun x => by rw [g.back,h.back],
   fun x => by rw [h.forth,g.forth]⟩
def inv (g : GL) : GL :=
  ⟨g.r,g.f, fun x y => by
    calc
      g.r (x ⊹ y) = g.r (g.f (g.r x ⊹ g.r y)) := by rw [g.lin,g.forth,g.forth]
      _ = _ := g.back _, g.forth,g.back⟩

theorem zero (g : GL) : g.f z = z := by
  have e := g.lin z z
  rw [self_add,self_add] at e
  exact e

def act (g : GL) : (k : Nat) → V (stage k) → V (stage k)
  | 0, x => g.f x
  | k+1, lo x => lo (act g k x)
  | k+1, hi x => hi (act g k x)

theorem linear (g : GL) (k : Nat) (x y : V (stage k)) :
    g.act k (x ⊹ y) = g.act k x ⊹ g.act k y := by
  induction k with
  | zero => exact g.lin x y
  | succ k ih =>
    change V (.next (stage k)) at x y
    cases x <;> cases y <;> first | exact congrArg lo (ih _ _) | exact congrArg hi (ih _ _)

theorem fixes (g : GL) (k : Nat) : g.act k z = z := by
  induction k with
  | zero => exact g.zero
  | succ k ih => exact congrArg lo ih

theorem identity (k : Nat) (x : V (stage k)) : unit.act k x = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change V (.next (stage k)) at x
    cases x with
    | lo a => exact congrArg lo (ih a)
    | hi a => exact congrArg hi (ih a)

theorem action (g h : GL) (k : Nat) (x : V (stage k)) :
    (g.comp h).act k x = g.act k (h.act k x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change V (.next (stage k)) at x
    cases x with
    | lo a => exact congrArg lo (ih a)
    | hi a => exact congrArg hi (ih a)

theorem undo (g : GL) (k : Nat) (x : V (stage k)) : g.inv.act k (g.act k x) = x := by
  induction k with
  | zero => exact g.back x
  | succ k ih =>
    change V (.next (stage k)) at x
    cases x with
    | lo a => exact congrArg lo (ih a)
    | hi a => exact congrArg hi (ih a)

theorem redo (g : GL) (k : Nat) (x : V (stage k)) : g.act k (g.inv.act k x) = x := by
  induction k with
  | zero => exact g.forth x
  | succ k ih =>
    change V (.next (stage k)) at x
    cases x with
    | lo a => exact congrArg lo (ih a)
    | hi a => exact congrArg hi (ih a)

theorem inj (g : GL) {k : Nat} {x y : V (stage k)} (e : g.act k x = g.act k y) : x = y :=
  (g.undo k x).symm.trans ((congrArg (g.inv.act k) e).trans (g.undo k y))

theorem nz (g : GL) {k : Nat} {x : V (stage k)} (d : x ≠ z) : g.act k x ≠ z :=
  fun e => d (g.inj (e.trans (g.fixes k).symm))

def vec : Nat → A
  | 0 => z
  | 1 => lo (lo (hi pt))
  | 2 => lo (hi (lo pt))
  | 3 => lo (hi (hi pt))
  | 4 => hi (lo (lo pt))
  | 5 => hi (lo (hi pt))
  | 6 => hi (hi (lo pt))
  | _ => hi (hi (hi pt))

def cycle (x : A) := vec (tableAt [0,2,4,6,3,1,7,5] (index x) 0)
def uncycle (x : A) := vec (tableAt [0,5,1,4,2,7,3,6] (index x) 0)
def rot : GL := ⟨cycle,uncycle,by decide +kernel,by decide +kernel,by decide +kernel⟩
def power : Nat → GL
  | 0 => unit
  | n+1 => rot.comp (power n)

theorem transitive : ∀ x y : A, x ≠ z → y ≠ z → ∃ u : A, (power (index u)).f x = y := by
  decide +kernel

abbrev Tag (k : Nat) := V (level (k+1))

def tag : (k : Nat) → V (stage k) → Tag k
  | 0, x => if x = z then lo pt else hi pt
  | k+1, lo x => lo (tag k x)
  | k+1, hi x => hi (tag k x)

theorem tag_zero (k : Nat) (x : V (stage k)) : tag k x = z ↔ x = z := by
  induction k with
  | zero => exact (show ∀ a : A, tag 0 a = z ↔ a = z by decide +kernel) x
  | succ k ih =>
    change V (.next (stage k)) at x
    cases x with
    | lo a => exact ⟨fun e => congrArg lo ((ih a).mp (lo.inj e)),
                     fun e => congrArg lo ((ih a).mpr (lo.inj e))⟩
    | hi a => exact ⟨fun e => False.elim (hi_ne _ e), fun e => False.elim (hi_ne _ e)⟩

theorem tags (g : GL) (k : Nat) (x : V (stage k)) : tag k (g.act k x) = tag k x := by
  induction k with
  | zero =>
    by_cases d : x = z
    · subst x; rw [g.fixes]
    · erw [tag,tag,ite_eq_right d,ite_eq_right (g.nz d)]
  | succ k ih =>
    change V (.next (stage k)) at x
    cases x with
    | lo a => exact congrArg lo (ih a)
    | hi a => exact congrArg hi (ih a)

theorem tag_complete (k : Nat) (x y : V (stage k)) (e : tag k x = tag k y) :
    ∃ g : GL, g.act k x = y := by
  induction k with
  | zero =>
    by_cases d : x = z
    · exact ⟨unit,(identity 0 x).trans (d.trans ((tag_zero 0 y).mp
        (e.symm.trans ((tag_zero 0 x).mpr d))).symm)⟩
    have dy : y ≠ z := fun h => d ((tag_zero 0 x).mp (e.trans ((tag_zero 0 y).mpr h)))
    obtain ⟨u,t⟩ := transitive x y d dy
    exact ⟨_,show (power (index u)).act 0 x = y from t⟩
  | succ k ih =>
    change V (.next (stage k)) at x y
    cases x <;> cases y
    · obtain ⟨g,h⟩ := ih _ _ (lo.inj e); exact ⟨g,congrArg lo h⟩
    · cases e
    · cases e
    · obtain ⟨g,h⟩ := ih _ _ (hi.inj e); exact ⟨g,congrArg hi h⟩

end GL
end SedenionPG32.CD
