import SedenionPG32.CDIncidence
-- Recursive index families reduce across stages during elaboration.
set_option backward.isDefEq.respectTransparency false

namespace SedenionPG32.CD
open V Incidence

/-- Linear index bijections preserving common membership in free cells. -/
structure Symmetry (k : Nat) where
  f : V (stage k) → V (stage k)
  r : V (stage k) → V (stage k)
  lin : ∀ x y, f (x ⊹ y) = f x ⊹ f y
  back : ∀ x, r (f x) = x
  forth : ∀ x, f (r x) = x
  adj : ∀ x y, Adj k x y ↔ Adj k (f x) (f y)

namespace Symmetry
variable {k : Nat}

def lift (g : GL) (k : Nat) : Symmetry k where
  f := g.act k
  r := g.inv.act k
  lin := g.linear k
  back := g.undo k
  forth := g.redo k
  adj x y := by
    refine ⟨preserves g,fun p => ?_⟩
    have h := preserves g.inv p
    rw [g.undo,g.undo] at h; exact h

def inv (g : Symmetry k) : Symmetry k where
  f := g.r
  r := g.f
  lin x y := by
    calc
      g.r (x ⊹ y) = g.r (g.f (g.r x ⊹ g.r y)) := by rw [g.lin,g.forth,g.forth]
      _ = _ := g.back _
  back := g.forth
  forth := g.back
  adj x y := by
    have h := g.adj (g.r x) (g.r y); rw [g.forth,g.forth] at h; exact h.symm

theorem zero (g : Symmetry k) : g.f z = z := by
  have e := g.lin z z; rw [self_add,self_add] at e; exact e

theorem inj (g : Symmetry k) {x y : V (stage k)} (e : g.f x = g.f y) : x = y :=
  (g.back x).symm.trans ((congrArg g.r e).trans (g.back y))

theorem nz (g : Symmetry k) {x : V (stage k)} (h : x ≠ z) : g.f x ≠ z :=
  fun e => h (g.inj (e.trans g.zero.symm))

theorem pins (g : Symmetry (k+1)) : g.f (top k) = top k := by
  apply apex (g.nz (hi_ne _))
  intro y
  have e := (g.adj _ _).mp (connects k (g.r y))
  rw [g.forth] at e; exact e

theorem maps_low (g : Symmetry (k+1)) (x : V (stage k)) :
    ∃ a : V (stage k), g.f (lo x) = lo a := by
  obtain ⟨d,y,p,u,v,w,t⟩ := low x
  apply lower
  refine ⟨fun e => d (g.inj (e.trans g.pins.symm)),g.f y,(g.adj _ _).mp p,g.nz u,
      fun e => v (g.inj e),fun e => w (g.inj (e.trans g.pins.symm)),fun e => t (g.inj ?_)⟩
  rw [g.lin,g.pins]; exact e

def dropBit {l : Level} : V (.next l) → V l
  | lo a | hi a => a

def down (g : Symmetry (k+1)) (x : V (stage k)) := dropBit (g.f (lo x))
theorem down_eq (g : Symmetry (k+1)) (x : V (stage k)) : g.f (lo x) = lo (g.down x) := by
  obtain ⟨a,h⟩ := g.maps_low x
  unfold down; rw [h]; rfl

def restrict (g : Symmetry (k+1)) : Symmetry k where
  f := g.down
  r := g.inv.down
  lin x y := by
    apply lo.inj
    change lo (g.down (x ⊹ y)) = lo (g.down x) ⊹ lo (g.down y)
    rw [← g.down_eq,← g.down_eq,← g.down_eq]
    exact g.lin (lo x) (lo y)
  back x := by
    apply lo.inj; rw [← g.inv.down_eq,← g.down_eq]
    exact g.back _
  forth x := by
    apply lo.inj; rw [← g.down_eq,← g.inv.down_eq]
    exact g.forth _
  adj x y := by
    have e := g.adj (lo x) (lo y)
    rw [g.down_eq,g.down_eq] at e
    exact (baseline _ _).symm.trans (e.trans (baseline _ _))

/-- No degree formula is needed. Recover each lower half and its new
    generator from incidence, then descend to the three-dimensional space. -/
theorem rigidity (k : Nat) (g : Symmetry k) : ∃ a : GL, ∀ x, g.f x = a.act k x := by
  induction k with
  | zero => exact ⟨⟨g.f,g.r,g.lin,g.back,g.forth⟩,fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨a,e⟩ := ih g.restrict
    have p : ∀ x, g.f (lo x) = lo (a.act k x) :=
      fun x => (g.down_eq x).trans (congrArg lo (e x))
    refine ⟨a,fun x => ?_⟩
    change V (.next (stage k)) at x
    cases x with
    | lo x => exact p x
    | hi x =>
      have q : lo x ⊹ top k = hi x := congrArg hi (add_z _)
      calc
        g.f (hi x) = g.f (lo x ⊹ top k) := congrArg _ q.symm
        _ = lo (a.act k x) ⊹ top k := by rw [g.lin,p,g.pins]
        _ = a.act (k+1) (hi x) := congrArg hi (add_z _)

theorem faithful (k : Nat) {g h : GL} (e : ∀ x, g.act k x = h.act k x) : ∀ i, g.f i = h.f i := by
  induction k with
  | zero => exact e
  | succ k ih => exact ih (fun x => lo.inj (e (lo x)))

theorem orbit (k : Nat) (a b : Cell k) :
    (∃ g : Symmetry k, ∀ i, cell k a i ↔ cell k b (g.f i)) ↔ GL.label k a = GL.label k b := by
  apply Iff.trans _ (GL.orbits k a b)
  constructor
  · rintro ⟨g,h⟩
    obtain ⟨u,e⟩ := rigidity k g
    refine ⟨u,fun i => ?_⟩; rw [← e]; exact h i
  · rintro ⟨u,h⟩; exact ⟨lift u k,h⟩
end Symmetry
end SedenionPG32.CD
