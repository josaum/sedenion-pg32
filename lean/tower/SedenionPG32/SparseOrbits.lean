import SedenionPG32.SparseFano
-- Recursive index families reduce across stages during elaboration.
set_option backward.isDefEq.respectTransparency false

namespace SedenionPG32.CD.Sparse.Action
open V
abbrev Punct (k : Nat) := {t : GL.Tag k // t ≠ z}
abbrev Branch (k : Nat) (X : Type) := X ⊕ (X ⊕ Punct k)
abbrev Row (k : Nat) (X : Type) := Unit ⊕ (Branch k X ⊕ Branch k X)

def Label : Nat → Type
  | 0 => Fin 9
  | k+1 => Row k (Label k)

def tagged {k : Nat} (u : Direction k) : Punct k :=
  ⟨GL.tag k u.val,fun e => u.property ((GL.tag_zero k _).mp e)⟩

def branch {k : Nat} {X Y : Type} (f : X → Y) : Body k X → Branch k Y
  | .inl a => .inl (f a)
  | .inr (.inl a) => .inr (.inl (f a))
  | .inr (.inr u) => .inr (.inr (tagged u))

def row {k : Nat} {X Y : Type} (f : X → Y) : Layer k X → Row k Y
  | .inl a => .inl a
  | .inr (.inl q) => .inr (.inl (branch f q))
  | .inr (.inr q) => .inr (.inr (branch f q))

def label : (k : Nat) → Code k → Label k
  | 0 => kind
  | k+1 => row (label k)

variable {k : Nat}
abbrev Part (k : Nat) := Body k (Code k)
abbrev L (b : Part k) := leftSet (axes k) b
abbrev R (b : Part k) := rightSet (axes k) b
def Pair (g : GL) (b c : Part k) := Sends g (L b) (L c) ∧ Sends g (R b) (R c)

theorem branch_orbits (ih : ∀ a b, Orbit (axes k a) (axes k b) ↔ label k a = label k b)
    (q r : Part k) :
    (∃ g, Pair g q r) ↔ branch (label k) q = branch (label k) r := by
  constructor
  · rintro ⟨g,p,t⟩
    have a := fun x => (codeSound k x).1
    rcases q with x|x|x <;> rcases r with y|y|y
    · exact congrArg Sum.inl ((ih _ _).mp ⟨g,p⟩)
    · exact False.elim (Sends.empty p (a x))
    · exact False.elim (Sends.empty t.symm (oneActive y))
    · exact False.elim (Sends.empty p.symm (a y))
    · exact congrArg (fun i => Sum.inr (Sum.inl i)) ((ih _ _).mp ⟨g,t⟩)
    · exact False.elim (Sends.empty p.symm (oneActive y))
    · exact False.elim (Sends.empty t (oneActive x))
    · exact False.elim (Sends.empty p (oneActive x))
    · have w : g.act k x.val = y.val := (p x.val x.property).mp rfl
      have e : tagged x = tagged y := Subtype.ext
        ((g.tags k x.val).symm.trans (congrArg (GL.tag k) w))
      exact congrArg (fun i => Sum.inr (Sum.inr i)) e
  · intro e
    rcases q with x|x|x <;> rcases r with y|y|y
    · obtain ⟨g,h⟩ := (ih x y).mpr (Sum.inl.inj e)
      exact ⟨g,h,fun _ _ => Iff.rfl⟩
    · cases e
    · cases e
    · cases e
    · obtain ⟨g,h⟩ := (ih x y).mpr (Sum.inl.inj (Sum.inr.inj e))
      exact ⟨g,fun _ _ => Iff.rfl,h⟩
    · cases e
    · cases e
    · cases e
    · have u : tagged x = tagged y := Sum.inr.inj (Sum.inr.inj e)
      have a := congrArg Subtype.val u
      obtain ⟨g,h⟩ := GL.tag_complete k x.val y.val a
      have p : Sends g (one x) (one y) := fun _ _ =>
        ⟨fun b => (congrArg _ b).trans h,fun b => g.inj (b.trans h.symm)⟩
      exact ⟨g,p,p⟩

theorem bare {g : GL} (q : Part k) (t : Bool)
    (h : Sends g (k:=k+1) (place (L q) (R q) t) (place blank blank true)) : False := by
  obtain ⟨p,r,_⟩ := Sends.place_iff.mp h
  rcases bodyActive (axes k) (fun a => (codeSound k a).1) q with a|a
  · exact p.empty a
  · exact r.empty a

theorem orbits (k : Nat) (a b : Code k) : Orbit (axes k a) (axes k b) ↔ label k a = label k b := by
  induction k with
  | zero => exact seed_orbits _ _
  | succ k ih =>
    change Layer k (Code k) at a b
    have step := branch_orbits ih
    constructor
    · rintro ⟨g,h⟩
      rcases a with x|x|x <;> rcases b with y|y|y
      · cases x; cases y; rfl
      · exact False.elim (bare y false (g:=g.inv) h.symm)
      · exact False.elim (bare y true (g:=g.inv) h.symm)
      · exact False.elim (bare x false (g:=g) h)
      · obtain ⟨p,q,_⟩ := (Sends.place_iff (g:=g) (k:=k) (s:=false) (t:=false)
          (A:=L x) (B:=R x) (C:=L y) (D:=R y)).mp h
        exact congrArg (fun i => Sum.inr (Sum.inl i)) ((step x y).mp ⟨g,p,q⟩)
      · have w := (Sends.place_iff (g:=g) (k:=k) (s:=false) (t:=true)
          (A:=L x) (B:=R x) (C:=L y) (D:=R y)).mp h
        cases w.2.2
      · exact False.elim (bare x true (g:=g) h)
      · have w := (Sends.place_iff (g:=g) (k:=k) (s:=true) (t:=false)
          (A:=L x) (B:=R x) (C:=L y) (D:=R y)).mp h
        cases w.2.2
      · obtain ⟨p,q,_⟩ := (Sends.place_iff (g:=g) (k:=k) (s:=true) (t:=true)
          (A:=L x) (B:=R x) (C:=L y) (D:=R y)).mp h
        exact congrArg (fun i => Sum.inr (Sum.inr i)) ((step x y).mp ⟨g,p,q⟩)
    · intro e
      rcases a with x|x|x <;> rcases b with y|y|y
      · cases x; cases y; exact ⟨_,reflexive _⟩
      · cases e
      · cases e
      · cases e
      · obtain ⟨g,p,q⟩ := (step x y).mpr (Sum.inl.inj (Sum.inr.inj e))
        exact ⟨g,(Sends.place_iff (g:=g) (A:=L x) (B:=R x) (C:=L y) (D:=R y) (k:=k) (s:=false) (t:=false)).mpr ⟨p,q,rfl⟩⟩
      · cases e
      · cases e
      · cases e
      · obtain ⟨g,p,q⟩ := (step x y).mpr (Sum.inr.inj (Sum.inr.inj e))
        exact ⟨g,(Sends.place_iff (g:=g) (A:=L x) (B:=R x) (C:=L y) (D:=R y) (k:=k) (s:=true) (t:=true)).mpr ⟨p,q,rfl⟩⟩

end SedenionPG32.CD.Sparse.Action
