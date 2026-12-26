import SedenionPG32.Results

/- Counting for an arbitrary demand. Covers may contain additional axes
   and overlap. A packing has no two vertices in a common free support. -/
namespace SedenionPG32.CD.Adaptive
open V Passes

variable {n : Level} {m l : Nat}

def Covered (S : V n → Prop) (m : Nat) :=
  ∃ X : Type, Size X m ∧ ∃ C : X → V n → Prop,
    (∀ x, Real.TwoSided (C x)) ∧ ∀ i, S i → i ≠ z → ∃ x, C x i

def Packed (S : V n → Prop) (m : Nat) :=
  ∃ f : Fin m → V n, (∀ i, S (f i) ∧ f i ≠ z) ∧
    ∀ i j, i ≠ j → f i ≠ f j ∧ ¬Anti (f i) (f j)

def Minimum (S : V n → Prop) (m : Nat) :=
  Covered S m ∧ ∀ k, Covered S k → m ≤ k

def Maximum (S : V n → Prop) (m : Nat) :=
  Packed S m ∧ ∀ k, Packed S k → k ≤ m

def Tight (k : Nat) :=
  ∀ (S : V (stage k) → Prop) [DecidablePred S], ∃ m, Covered S m ∧ Packed S m

theorem finSize (m : Nat) : Size (Fin m) m :=
  ⟨Fin.val, fun i => i.isLt, fun _ _ h => Fin.ext h, fun i h => ⟨⟨i,h⟩,rfl⟩⟩

def fz {m : Nat} : Fin (m+1) := ⟨0,Nat.zero_lt_succ _⟩

theorem selectFin {X : Type} (P : Fin m → X → Prop) (h : ∀ i, ∃ x, P i x) :
    ∃ f : Fin m → X, ∀ i, P i (f i) := by
  induction m with
  | zero => exact ⟨fun i => False.elim (Nat.not_lt_zero _ i.isLt),
      fun i => False.elim (Nat.not_lt_zero _ i.isLt)⟩
  | succ m ih =>
    obtain ⟨x,a⟩ := h fz
    obtain ⟨g,b⟩ := ih (fun i => P i.succ) (fun i => h i.succ)
    let f : Fin (m+1) → X := fun
      | ⟨0,_⟩ => x
      | ⟨i+1,e⟩ => g ⟨i,Nat.lt_of_succ_lt_succ e⟩
    refine ⟨f,?_⟩
    rintro ⟨i,e⟩
    cases i with
    | zero => exact a
    | succ i => exact b ⟨i,Nat.lt_of_succ_lt_succ e⟩

/-- Remove one point from each end of an injection. If the last codomain
    slot occurs on the residual domain, move it to the vacated slot. -/
theorem pigeon (f : Fin m → Nat) (lt : ∀ i, f i < l)
    (inj : ∀ i j, f i = f j → i = j) : m ≤ l := by
  induction m generalizing l with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    cases l with
    | zero => exact False.elim (Nat.not_lt_zero _ (lt fz))
    | succ l =>
      have ne : ∀ i : Fin m, f i.succ ≠ f fz := by
        intro i e
        have h : i.val+1 = 0 := congrArg Fin.val (inj _ _ e)
        cases h
      let g (i : Fin m) := if f i.succ = l then f fz else f i.succ
      apply Nat.succ_le_succ
      refine ih g ?_ ?_
      · intro i; unfold g
        by_cases h : f i.succ = l
        · rw [ite_eq_left h]
          exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (lt fz)) (fun e => ne i (h.trans e.symm))
        · rw [ite_eq_right h]
          exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (lt _)) h
      intro i j e; unfold g at e
      apply Fin.succ_inj.mp
      apply inj
      by_cases a : f i.succ = l
      · by_cases b : f j.succ = l
        · exact a.trans b.symm
        rw [ite_eq_left a,ite_eq_right b] at e
        exact False.elim (ne j e.symm)
      by_cases b : f j.succ = l
      · rw [ite_eq_right a,ite_eq_left b] at e
        exact False.elim (ne i e)
      rw [ite_eq_right a,ite_eq_right b] at e
      exact e

theorem enumerate {X : Type} (s : Size X m) :
    ∃ f : Fin m → X, ∀ i j, f i = f j → i = j := by
  obtain ⟨g,p⟩ := s
  obtain ⟨f,h⟩ := selectFin (fun i : Fin m => fun x => g x = i.val) (fun i => p.onto _ i.isLt)
  exact ⟨f,fun i j e => Fin.ext ((h i).symm.trans ((congrArg g e).trans (h j)))⟩

theorem compare {X Y : Type} (a : Size X m) (b : Size Y l) (f : X → Y)
    (inj : ∀ i j, f i = f j → i = j) : m ≤ l := by
  obtain ⟨u,h⟩ := enumerate a
  obtain ⟨g,p⟩ := b
  exact pigeon (fun i => g (f (u i))) (fun i => p.lt _) (fun i j e => h i j (inj _ _ (p.inj _ _ e)))

theorem weak {S : V n → Prop} (p : Packed S m) (c : Covered S l) : m ≤ l := by
  obtain ⟨f,a,b⟩ := p
  obtain ⟨X,s,C,u,v⟩ := c
  obtain ⟨g,h⟩ := selectFin (fun i x => C x (f i)) (fun i => v _ (a i).1 (a i).2)
  refine compare (finSize m) s g ?_
  intro i j e
  by_cases d : i = j
  · exact d
  have t := Real.necessary _ (u (g i))
  exact False.elim ((b i j d).2 (t _ _ (h i) (by rw [e]; exact h j)
    (a i).2 (a j).2 (b i j d).1))

theorem bands (k : Nat) (S : V (stage k) → Prop) : Covered S (2^k) :=
  ⟨Tag k,count k,band k,band_free k,fun i _ _ => ⟨color k i,rfl⟩⟩

theorem small (k : Nat) (e : k ≤ 1) : Tight k := by
  intro S d
  have t : Decidable (Active S) := by unfold Active; infer_instance
  cases t with
  | isFalse h =>
    refine ⟨0,⟨Fin 0,finSize 0,fun _ _ => False,?_,?_⟩,?_,?_,?_⟩
    · exact fun i => False.elim (Nat.not_lt_zero _ i.isLt)
    · exact fun i a b => False.elim (h ⟨i,a,b⟩)
    · exact fun _ => z
    · exact fun i => False.elim (Nat.not_lt_zero _ i.isLt)
    · exact fun i => False.elim (Nat.not_lt_zero _ i.isLt)
  | isTrue h =>
    obtain ⟨i,a,x⟩ := h
    have t : Decidable (Compatible S) := by unfold Compatible Anti; infer_instance
    cases t with
    | isTrue ok =>
      exact ⟨1,⟨Fin 1,finSize 1,fun _ => S,fun _ => Real.sufficient _ ok,
        fun _ u _ => ⟨fz,u⟩⟩,fun _ => i,fun _ => ⟨a,x⟩,
        fun u v q => False.elim (q ((by decide : ∀ u v : Fin 1, u = v) u v))⟩
    | isFalse bad =>
      have eq : k = 1 := by
        cases k with
        | zero => exact False.elim (bad (compatible_mono (fun _ _ => True.intro) octonions))
        | succ k => exact congrArg Nat.succ (Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ e))
      obtain ⟨u,v,c,p,q,r,s,t,h⟩ := bad_column _ bad
      have fail : ¬Anti u v := by
        intro g
        have z0 := h.symm.trans (g c)
        revert z0; cases chain v u c <;> decide
      let f (w : Fin 2) := if w.val = 0 then u else v
      have cases2 : ∀ w : Fin 2, w = fz ∨ w = fz.succ := by decide
      have two : 2^k = 2 := by rw [eq]
      refine ⟨2,two ▸ bands k S,f,?_,?_⟩
      · intro w; rcases cases2 w with e|e <;> subst w
        · exact ⟨p,r⟩
        · exact ⟨q,s⟩
      intro w b ne
      rcases cases2 w with e|e <;> rcases cases2 b with j|j <;> subst w <;> subst b
      · exact False.elim (ne rfl)
      · exact ⟨t,fail⟩
      · exact ⟨Ne.symm t,fun p => fail (Anti.symm p)⟩
      · exact False.elim (ne rfl)

end SedenionPG32.CD.Adaptive
