import SedenionPG32.SparseUnique

namespace SedenionPG32.CD.Sparse
open V
variable {n : Level} {k : Nat} {X : Type}

theorem inactiveBlank {A : V n → Prop} (h : ¬ Active A) : Same A blank :=
  fun i d => ⟨fun a => False.elim (h ⟨i,a,d⟩),fun f => False.elim f⟩

def Covers (f : X → V n → Prop) :=
  ∀ (S : V n → Prop), DecidablePred S → Active S → Compatible S → ∃ c, Same S (f c)

/-- Construct the two subcodes or identify the shared direction by inspection.
    The scalar axis can be present or absent. -/
theorem liftCover (f : X → V (stage k) → Prop) (cov : Covers f) :
    Covers (layer f) := by
  intro S d act ok
  let A := lower S
  let B := upperPart S
  letI da : DecidablePred A := fun i => d (lo i)
  letI db : DecidablePred B := fun i => d (hi i)
  letI : Decidable (Active A) := by unfold Active; infer_instance
  letI : Decidable (Active B) := by unfold Active; infer_instance
  obtain ⟨u,v,cap⟩ := (split S).mp ok
  have make (q : Body k X) (l : Same A (leftSet f q)) (r : Same B (rightSet f q)) :
      ∃ c, Same S (layer f c) := by
    by_cases e : S (hi z)
    · exact ⟨.inr (.inr q),agrees (T:=S) (g:=true) l r ⟨fun _ => rfl,fun _ => e⟩⟩
    · exact ⟨.inr (.inl q),agrees (T:=S) (g:=false) l r
        ⟨fun h => False.elim (e h),fun h => by cases h⟩⟩
  by_cases a : Active A
  · by_cases b : Active B
    · obtain ⟨i,p,di⟩ := a
      obtain ⟨j,r,dj⟩ := b
      have e := cap i j p r di dj
      subst j
      apply make (.inr (.inr ⟨i,di⟩))
      · intro x dx
        change A x ↔ x = i
        exact ⟨fun w => cap x i w r dx di,fun h => h.symm ▸ p⟩
      · intro x dx
        change B x ↔ x = i
        exact ⟨fun w => (cap i x p w di dx).symm,fun h => h.symm ▸ r⟩
    · obtain ⟨c,w⟩ := cov A da a u
      exact make (.inl c) w (inactiveBlank b)
  · by_cases b : Active B
    · obtain ⟨c,w⟩ := cov B db b v
      exact make (.inr (.inl c)) (inactiveBlank a) w
    · have hz : S (hi z) := by
        obtain ⟨i,p,dz⟩ := act
        cases i with
        | lo i => exact False.elim (a ⟨i,p,fun e => dz (congrArg lo e)⟩)
        | hi i =>
          by_cases e : i = z
          · subst i; exact p
          · exact False.elim (b ⟨i,p,e⟩)
      exact ⟨.inl (),agrees (T:=S) (g:=true) (inactiveBlank a) (inactiveBlank b)
        ⟨fun _ => rfl,fun _ => hz⟩⟩

theorem cover (k : Nat) : Covers (axes k) := by
  induction k with
  | zero => exact fun S d a _ => @seedCover S d a
  | succ k ih => exact liftCover (axes k) ih

/-- Every nonempty decidable imaginary support is free against the whole
    algebra on both sides exactly when it is represented by a unique code. -/
theorem supportClassification (R : Type) [Scalar R] (k : Nat) (S : V (stage k) → Prop)
    [d : DecidablePred S] (a : Active S) :
    (Free R S ∧ RightFree R S) ↔
    ∃ c : Code k, Same S (axes k c) ∧ ∀ t, Same S (axes k t) → t = c := by
  constructor
  · intro h
    obtain ⟨c,e⟩ := cover k S d a ((free_iff R S).mp h.1)
    exact ⟨c,e,fun t r => uniqueCode k t c (fun i v => (r i v).symm.trans (e i v))⟩
  · rintro ⟨c,e,_⟩
    exact both_sides (transfer e (codeSound k c).2)

end SedenionPG32.CD.Sparse
