import SedenionPG32.SparseTheorem
import SedenionPG32.CDDoubling
namespace SedenionPG32.CD.Sparse.Action
open V
variable {k : Nat} {S T : Pred k}

/-- Preservation by every linear octonion-index permutation, at arbitrary depth.
    This uses both inherited halves and rigidity of a mixed pair. -/
theorem preserves (g : GL) (k : Nat) (S : Pred k) (p : Compatible S) :
    Compatible (fun i => S (g.act k i)) := by
  induction k with
  | zero => exact compatible_mono (fun _ _ => True.intro) octonions
  | succ k ih =>
    obtain ⟨a,b,c⟩ := (Sparse.split (k:=k) S).mp p
    apply (Sparse.split (k:=k) _).mpr
    refine ⟨ih (lower S) a,ih (upperPart S) b,?_⟩
    intro i j u v d e
    exact g.inj (c _ _ u v (g.nz d) (g.nz e))

theorem action (g : GL) (k : Nat) (a : Code k) : ∃ b : Code k,
    Sends g (axes k a) (axes k b) ∧ ∀ c : Code k, Sends g (axes k a) (axes k c) → c = b := by
  let T := fun i => axes k a (g.inv.act k i)
  let d : DecidablePred T := fun i => axesDec k a _
  obtain ⟨⟨i,f,p⟩,q⟩ := codeSound k a
  have t : Active T := ⟨g.act k i,by unfold T; rw [g.undo]; exact f,g.nz p⟩
  obtain ⟨b,m⟩ := cover k T d t (preserves g.inv k _ q)
  have r : Sends g (axes k a) (axes k b) := by
    intro j e
    have h := m _ (g.nz e); unfold T at h; rw [g.undo] at h; exact h
  refine ⟨b,r,fun c h => uniqueCode k c b ?_⟩
  intro j e
  exact (h.symm j e).trans (r.symm j e).symm

theorem real_orbits (k : Nat) (S : Pred k) [DecidablePred S] :
    (Active S ∧ Real.TwoSided S) ↔
      ∃ u, Classifies k S u ∧ ∀ v, Classifies k S v → v = u := by
  apply Iff.trans _ (classify k S)
  exact ⟨fun p => ⟨p.1,(Real.dense_both S).mp p.2⟩,
    fun p => ⟨p.1,(Real.dense_both S).mpr p.2⟩⟩

/-- A direct criterion on predicates, without a closure hypothesis or preselected codes. -/
theorem real_orbit_iff (k : Nat) (S T : Pred k) [DecidablePred S] [DecidablePred T]
    (a : Active S) (b : Active T) (p : Real.TwoSided S) (q : Real.TwoSided T) :
    Orbit S T ↔ ∃ u, Classifies k S u ∧ Classifies k T u := by
  obtain ⟨x,h,_⟩ := (real_orbits k S).mp ⟨a,p⟩
  obtain ⟨y,t,_⟩ := (real_orbits k T).mp ⟨b,q⟩
  constructor
  · intro e; have r := (orbit_iff h t).mp e; subst y; exact ⟨x,h,t⟩
  · rintro ⟨u,c,d⟩; exact (orbit_iff c d).mpr rfl

end SedenionPG32.CD.Sparse.Action
