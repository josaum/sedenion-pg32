import SedenionPG32.CDExceptions

/- Signed basis tensor. Each of its three matrix views has a partition
   into signed permutation blocks, after dropping identically zero columns
   in the first view. Corrections may depend on the block. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive Passes

variable {k n m : Nat} {S : V (stage k) → Prop} [DecidablePred S]

variable {l : Level} {i j z0 : V l}

def entry (i j u : V l) : Int :=
  L i (fun x => if x=j then (1 : Int) else 0) u

theorem entryValue (i j u : V l) :
    entry i j u = if u = i ⊹ j then phase (s i j) (1 : Int) else 0 := by
  change phase (s i (i ⊹ u)) (if i ⊹ u = j then (1:Int) else 0) = _
  by_cases h : u = i ⊹ j
  · subst u; rw [SedenionPG32.CD.cancel,ite_eq_left rfl,ite_eq_left rfl]
  have q : i ⊹ u ≠ j := fun e => h ((SedenionPG32.CD.cancel i u).symm.trans (congrArg (add i) e))
  rw [ite_eq_right h,ite_eq_right q,phase_zero]

theorem unsignedEntry (i j u : V l) :
    entry i j u * entry i j u = if u = i ⊹ j then (1 : Int) else 0 := by
  rw [entryValue]
  by_cases h : u = i ⊹ j
  · rw [ite_eq_left h,ite_eq_left h]
    cases s i j <;> rfl
  rw [ite_eq_right h,ite_eq_right h]; rfl

theorem correctColumn (i j u : V l) :
    phase (s i j) (entry i j u) = if u = i ⊹ j then (1 : Int) else 0 := by
  rw [entryValue]
  by_cases h : u = i ⊹ j
  · rw [ite_eq_left h,ite_eq_left h]
    cases s i j <;> rfl
  rw [ite_eq_right h,ite_eq_right h,phase_zero]

theorem legA (j x y : V l) :
    phase (s y j) (entry x j (y ⊹ j)) = if x=y then (1 : Int) else 0 := by
  by_cases d : x=y
  · subst x; rw [correctColumn,ite_eq_left rfl,ite_eq_left rfl]
  have ne : y ⊹ j ≠ x ⊹ j := by
    intro e
    rw [comm y j,comm x j] at e
    have q := congrArg (add j) e
    rw [SedenionPG32.CD.cancel,SedenionPG32.CD.cancel] at q
    exact d q.symm
  rw [entryValue,ite_eq_right ne,ite_eq_right d,phase_zero]

theorem legB (i x y : V l) :
    phase (s i y) (entry i x (i ⊹ y)) = if x=y then (1 : Int) else 0 := by
  by_cases d : x=y
  · subst x; rw [correctColumn,ite_eq_left rfl,ite_eq_left rfl]
  have ne : i ⊹ y ≠ i ⊹ x := by
    intro e
    have q := congrArg (add i) e
    rw [SedenionPG32.CD.cancel,SedenionPG32.CD.cancel] at q
    exact d q.symm
  rw [entryValue,ite_eq_right ne,ite_eq_right d,phase_zero]

theorem legC (i x y : V l) :
    phase (s i (i ⊹ y)) (entry i (i ⊹ y) x) = if x=y then (1 : Int) else 0 := by
  rw [correctColumn,SedenionPG32.CD.cancel]

def Blocks (P : V l → Prop) (p : Nat) :=
  Size {x // P x} p ∧
  (∀ j x y, P x → P y → phase (s y j) (entry x j (y ⊹ j)) = if x=y then (1 : Int) else 0) ∧
  (∀ i x y, P i → phase (s i y) (entry i x (i ⊹ y)) = if x=y then (1 : Int) else 0) ∧
  (∀ i x y, P i → phase (s i (i ⊹ y)) (entry i (i ⊹ y) x) = if x=y then (1 : Int) else 0)

theorem signedBlocks {P : V l → Prop} (v : Size {x // P x} m) : Blocks P m :=
  ⟨v,fun j x y _ _ => legA j x y,fun i x y _ => legB i x y,fun i x y _ => legC i x y⟩


theorem gaugeBit : ∀ a b c d e f g h : Bool,
    (a ^^ f ^^ g) = false → (e ^^ b ^^ g) = false →
    (c ^^ f ^^ h) = false → (e ^^ d ^^ h) = false → (a ^^ d) = (c ^^ b) :=
  by decide +kernel

theorem noSignGauge (a b c : V l → Bool) (x y : V l) (p : x ≠ z) (q : y ≠ z) (d : x ≠ y) :
    ¬(∀ i j, s i j = (a i ^^ b j ^^ c (i ⊹ j))) := by
  intro g
  have left0 (i) := (g i z).symm.trans (unitR i)
  have right0 (i) := (g z i).symm.trans (unitL i)
  have h := gaugeBit (a x) (b x) (a y) (b y) (a z) (b z) (c x) (c y)
    (by have t := left0 x; rw [add_z] at t; exact t) (by have t := right0 x; rw [z_add] at t; exact t)
    (by have t := left0 y; rw [add_z] at t; exact t) (by have t := right0 y; rw [z_add] at t; exact t)
  have r := skew p q d
  rw [g y x,g x y,h,comm x y] at r
  exact (by decide +kernel : ∀ t : Bool, t ≠ !t) _ r

end SedenionPG32.CD.Ratio
