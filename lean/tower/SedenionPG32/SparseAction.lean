import SedenionPG32.SparseCensus
import SedenionPG32.CDDistribution
namespace SedenionPG32.CD.Sparse
open V
namespace Action

abbrev Pred (k : Nat) := V (stage k) → Prop
def Sends (g : GL) {k : Nat} (S T : Pred k) := ∀ i, i ≠ z → (S i ↔ T (g.act k i))
def Orbit {k : Nat} (S T : Pred k) := ∃ g, Sends g S T
variable {k : Nat} {S T U : Pred k} {g h : GL}

theorem Sends.symm (p : Sends g S T) : Sends g.inv T S := by
  intro i d
  have u := p (g.inv.act k i) (g.inv.nz d)
  rw [g.redo] at u; exact u.symm

theorem Sends.thenDo (p : Sends g S T) (q : Sends h T U) : Sends (h.comp g) S U := by
  intro i d; rw [GL.action]; exact (p i d).trans (q _ (g.nz d))

theorem Sends.empty (p : Sends g S blank) (a : Active S) : False := by
  obtain ⟨i,b,d⟩ := a; exact (p i d).mp b

theorem reflexive (S : Pred k) : Sends GL.unit S S := by
  intro i _; rw [GL.identity]

theorem Sends.place_iff {A B C D : Pred k} {s t : Bool} :
    Sends g (k:=k+1) (place A B s) (place C D t) ↔ Sends g A C ∧ Sends g B D ∧ s = t := by
  constructor
  · intro p
    refine ⟨fun i d => p (lo i) (lo_ne d),?_,?_⟩
    · intro i d
      have u := p (hi i) (hi_ne _)
      change place A B s (hi i) ↔ place C D t (hi (g.act k i)) at u
      rw [place,place,ite_eq_right d,ite_eq_right (g.nz d)] at u; exact u
    · have u := p (hi z) (hi_ne _)
      change place A B s (hi z) ↔ place C D t (hi (g.act k z)) at u
      rw [g.fixes] at u
      have e := (generator A B s).symm.trans (u.trans (generator C D t))
      cases s <;> cases t <;> first | rfl | exact False.elim (by cases e.mp rfl) | exact False.elim (by cases e.mpr rfl)
  · rintro ⟨a,b,e⟩ i d
    subst t
    change V (.next (stage k)) at i
    cases i with
    | lo j => exact a j (fun p => d (congrArg lo p))
    | hi j =>
      change place A B s (hi j) ↔ place C D s (hi (g.act k j))
      by_cases p : j = z
      · subst j; rw [g.fixes]; exact (generator _ _ _).trans (generator _ _ _).symm
      · rw [place,place,ite_eq_right p,ite_eq_right (g.nz p)]; exact b j p

/-- Invariance of cardinality, proved without identifying pointwise equal functions. -/
theorem step {n : Level} (f : V (.next n) → Nat) : vSum f = vSum (fun i => f (lo i)) + vSum (fun i => f (hi i)) := rfl

theorem sum_eq {n : Level} {f g : V n → Nat} (h : ∀ i, f i = g i) : vSum f = vSum g := by
  induction n with
  | base => exact h pt
  | next n ih =>
    rw [vSum,step g,ih (f:=fun i => f (lo i)) (g:=fun i => g (lo i)) (fun i => h (lo i)),
      ih (f:=fun i => f (hi i)) (g:=fun i => g (hi i)) (fun i => h (hi i))]

theorem sum_add {n : Level} (f g : V n → Nat) :
    vSum (fun i => f i + g i) = vSum f + vSum g := by
  induction n with
  | base => rfl
  | next n ih =>
    rw [vSum,ih (fun i => f (lo i)) (fun i => g (lo i)),ih (fun i => f (hi i)) (fun i => g (hi i)),
      step f,step g, ← Nat.add_assoc, Nat.add_right_comm _ (vSum (fun i => g (lo i))), Nat.add_assoc]

theorem sum_swap {n m : Level} (f : V n → V m → Nat) :
    vSum (fun i => vSum (f i)) = vSum (fun j => vSum (fun i => f i j)) := by
  induction n with
  | base => rfl
  | next n ih =>
    rw [vSum,ih (fun i j => f (lo i) j),ih (fun i j => f (hi i) j),← sum_add]; rfl

theorem sum_zero {n : Level} {f : V n → Nat} (h : ∀ i, f i = 0) : vSum f = 0 := by
  induction n with
  | base => exact h pt
  | next n ih =>
    have a := ih (f:=fun i => f (lo i)) (fun i => h (lo i))
    have b := ih (f:=fun i => f (hi i)) (fun i => h (hi i))
    rw [vSum,a,b]

theorem sum_point {n : Level} (f : V n → Nat) (a : V n) (h : ∀ i, i ≠ a → f i = 0) :
    vSum f = f a := by
  induction a with
  | pt => rfl
  | lo a ih =>
    have u := ih (fun i => f (lo i)) (fun i d => h _ (fun e => d (lo.inj e)))
    have v := sum_zero (f:=fun i => f (hi i)) (fun i => h _ (by intro t; cases t))
    rw [vSum,u,v,Nat.add_zero]
  | hi a ih =>
    have u := ih (fun i => f (hi i)) (fun i d => h _ (fun e => d (hi.inj e)))
    have v := sum_zero (f:=fun i => f (lo i)) (fun i => h _ (by intro t; cases t))
    rw [vSum,u,v,Nat.zero_add]

theorem permute (g : GL) (k : Nat) (f : V (stage k) → Nat) :
    vSum (fun i => f (g.act k i)) = vSum f := by
  let w := fun i j => if j = g.act k i then f j else 0
  have a : ∀ i, vSum (w i) = f (g.act k i) := by
    intro i; rw [sum_point (w i) (g.act k i) (fun j d => ite_eq_right d)]
    unfold w; rw [ite_eq_left rfl]
  have b : ∀ j, vSum (fun i => w i j) = f j := by
    intro j
    have e : ∀ i, i ≠ g.inv.act k j → w i j = 0 := by
      intro i d; apply ite_eq_right
      exact fun p => d (g.inj (p.symm.trans (g.redo k j).symm))
    rw [sum_point _ _ e]; unfold w; rw [g.redo,ite_eq_left rfl]
  exact (sum_eq a).symm.trans ((sum_swap w).trans (sum_eq b))

def Line (S : Pred 0) := ∃ i j, i ≠ z ∧ j ≠ z ∧ i ≠ j ∧ S i ∧ S j ∧ S (i ⊹ j)
theorem Sends.line {P Q : Pred 0} (p : Sends g P Q) (h : Line P) : Line Q := by
  obtain ⟨i,j,a,b,d,x,y,t⟩ := h
  refine ⟨_,_,g.nz a,g.nz b,fun e => d (g.inj e),(p i a).mp x,(p j b).mp y,?_⟩
  rw [← g.linear]; exact (p _ (sum_ne d)).mp t

end Action
end SedenionPG32.CD.Sparse
