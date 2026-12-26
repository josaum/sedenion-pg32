import SedenionPG32.CDRealFree
import SedenionPG32.CDCount
namespace SedenionPG32.CD.Real
open V
variable {n : Level}

def delta (a : V n) (r : Real) (i : V n) := if i = a then r else 0

def synth : Coeffs n → Vector n
  | [], _ => 0
  | (a,r)::t,i => delta a r i + synth t i

def realize (r : Real) (t : Coeffs n) (i : V n) := delta z r i + synth t i
def Null (x : Vector n) := ∀ i, x i ≈ᵣ 0
def On (S : V n → Prop) (x : Vector n) := ∀ i, i ≠ z → ¬ S i → x i ≈ᵣ 0

theorem left_zero (a : Real) : 0 + a ≈ᵣ a := (addC _ _).trans (addZ _)

theorem outside {S : V n → Prop} {t : Coeffs n} (v : Shape S t) (i : V n)
    (d : ∀ j, j ≠ z → S j → i ≠ j) : synth t i ≈ᵣ 0 := by
  induction t generalizing S with
  | nil => exact reflexive _
  | cons p t ih =>
    obtain ⟨a,r⟩ := p
    obtain ⟨q,s,h⟩ := v
    rw [synth,delta,ite_eq_right (d a q s)]
    exact (left_zero _).trans (ih h (fun j e u => d j e u.1))

theorem realize_on {S : V n → Prop} {t : Coeffs n} (r : Real) (h : Shape S t) :
    On S (realize r t) := by
  intro i e q; rw [realize,delta,ite_eq_right e]
  exact (left_zero _).trans (outside h i (fun j _ s u => q (u.symm ▸ s)))

theorem synth_null {S : V n → Prop} {t : Coeffs n} (v : Shape S t) :
    Null (synth t) ↔ Silent t := by
  induction t generalizing S with
  | nil => exact ⟨fun _ => True.intro,fun _ _ => reflexive _⟩
  | cons p t ih =>
    obtain ⟨a,r⟩ := p
    obtain ⟨_,_,h⟩ := v
    have u := outside h a (fun _ _ e => e.2)
    constructor
    · intro b
      have e := b a; rw [synth,delta,ite_eq_left rfl] at e
      have c := (((reflexive r).add u).trans (addZ _)).symm.trans e
      refine ⟨c,(ih h).mp (fun i => ?_)⟩
      by_cases q : i = a
      · subst i; exact u
      · have w := b i; rw [synth,delta,ite_eq_right q] at w
        exact (left_zero _).symm.trans w
    · intro e i
      have b : delta a r i ≈ᵣ 0 := by
        unfold delta; split
        · exact e.1
        · exact reflexive _
      exact (b.add ((ih h).mpr e.2 i)).trans (addZ _)

theorem null_iff {S : V n → Prop} (r : Real) {t : Coeffs n} (v : Shape S t) :
    Null (realize r t) ↔ r ≈ᵣ 0 ∧ Silent t := by
  have u := outside v z (fun _ e _ => Ne.symm e)
  constructor
  · intro b
    have e := b z; rw [realize,delta,ite_eq_left rfl] at e
    refine ⟨(((reflexive r).add u).trans (addZ _)).symm.trans e,(synth_null v).mp (fun i => ?_)⟩
    by_cases q : i = z
    · subst i; exact u
    · have w := b i; rw [realize,delta,ite_eq_right q] at w
      exact (left_zero _).symm.trans w
  · rintro ⟨p,h⟩ i
    have b : delta z r i ≈ᵣ 0 := by
      unfold delta; split
      · exact p
      · exact reflexive _
    exact (b.add ((synth_null v).mpr h i)).trans (addZ _)

/-- A finite slot list exists for every vector, with no equality test on its entries. -/
theorem fill (x : Vector n) (m : Nat) (S : V n → Prop) [d : DecidablePred S]
    (h : ∀ i, i ≠ z → S i → index i < m) :
    ∃ t, Shape S t ∧ ∀ i, i ≠ z → S i → synth t i ≈ᵣ x i := by
  induction m generalizing S with
  | zero => exact ⟨[],True.intro,fun i e p => False.elim (Nat.not_lt_zero _ (h i e p))⟩
  | succ m ih =>
    cases scan (fun i => ¬(i ≠ z ∧ S i ∧ index i = m)) with
    | inl u =>
      exact ih S (fun i e p => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (h i e p))
        (fun t => u i ⟨e,p,t⟩))
    | inr u =>
      obtain ⟨a,q⟩ := u
      have w : a ≠ z ∧ S a ∧ index a = m := by
        by_cases e : a ≠ z ∧ S a ∧ index a = m
        · exact e
        · exact False.elim (q e)
      let T := fun i => S i ∧ a ≠ i
      letI : DecidablePred T := fun i => by unfold T; infer_instance
      have t : ∀ i, i ≠ z → T i → index i < m := by
        intro i e p
        apply Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (h i e p.1))
        exact fun f => p.2 ((index_numbers n).inj _ _ (w.2.2.trans f.symm))
      obtain ⟨l,v,f⟩ := ih T t
      refine ⟨(a,x a)::l,⟨w.1,w.2.1,v⟩,fun i e p => ?_⟩
      by_cases b : i = a
      · subst i; rw [synth,delta,ite_eq_left rfl]
        exact ((reflexive _).add (outside v a (fun _ _ s => s.2))).trans (addZ _)
      · rw [synth,delta,ite_eq_right b]
        exact (left_zero _).trans (f i e ⟨p,Ne.symm b⟩)

theorem expansion (S : V n → Prop) [DecidablePred S] (x : Vector n) (h : On S x) :
    ∃ t, Shape S t ∧ ∀ i, realize (x z) t i ≈ᵣ x i := by
  obtain ⟨t,v,f⟩ := fill x (2^depth n) S (fun i _ _ => CD.bound i)
  refine ⟨t,v,fun i => ?_⟩
  by_cases d : i = z
  · subst i; rw [realize,delta,ite_eq_left rfl]
    exact ((reflexive _).add (outside v z (fun _ e _ => Ne.symm e))).trans (addZ _)
  · by_cases p : S i
    · rw [realize,delta,ite_eq_right d]; exact (left_zero _).trans (f i d p)
    · exact (realize_on _ v i d p).trans (h i d p).symm

end SedenionPG32.CD.Real
