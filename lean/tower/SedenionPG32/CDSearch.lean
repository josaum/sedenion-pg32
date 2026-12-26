import SedenionPG32.CDGap

/- Exact finite search on a demand. A branch is pruned as soon
   as a colour class contains an incompatible pair. No coefficient equality
   test, real arithmetic or choice principle enters the search. -/
namespace SedenionPG32.CD.Adaptive
open V
variable {n : Level} {m : Nat}

def Legal (P : V n → Prop) (m : Nat) (f : V n → Nat) :=
  ∀ i, P i → f i < m ∧ ∀ j, P j → f i = f j → i ≠ j → Anti i j

theorem restrict {P Q : V n → Prop} {f g : V n → Nat}
    (ok : Legal P m f) (sub : ∀ i, Q i → P i) (eq : ∀ i, Q i → g i = f i) :
    Legal Q m g := by
  intro i hi
  obtain ⟨b,h⟩ := ok i (sub i hi)
  rw [eq i hi]
  exact ⟨b,fun j hj e => h j (sub j hj) (e.trans (eq j hj))⟩

def inside (x : V n) : List (V n) → Prop
  | [] => False
  | i :: t => x = i ∨ inside x t

instance insideDec (x : V n) : (l : List (V n)) → Decidable (inside x l)
  | [] => isFalse (fun h => h)
  | i :: t => @instDecidableOr _ _ (decEq x i) (insideDec x t)

def scope (l : List (V n)) (i : V n) := inside i l
instance scopeDec (l : List (V n)) (i : V n) : Decidable (scope l i) := insideDec i l

def collect (S : V n → Prop) [DecidablePred S] :
    (l : Level) → (V l → V n) → List (V n) → List (V n)
  | .base, g, t => if S (g pt) ∧ g pt ≠ z then g pt :: t else t
  | .next l, g, t =>
    collect S l (fun i => g (lo i)) (collect S l (fun i => g (hi i)) t)

theorem collected (S : V n → Prop) [DecidablePred S] (l : Level)
    (g : V l → V n) (t : List (V n)) (x : V n) :
    inside x (collect S l g t) ↔
      ((∃ i, x = g i) ∧ S x ∧ x ≠ z) ∨ inside x t := by
  induction l generalizing t with
  | base =>
    rw [collect]
    by_cases h : S (g pt) ∧ g pt ≠ z
    · rw [ite_eq_left h]
      constructor
      · intro e
        change x = g pt ∨ _ at e
        rcases e with e|e
        · subst x; exact .inl ⟨⟨pt,rfl⟩,h⟩
        · exact .inr e
      rintro (⟨⟨i,e⟩,_⟩|a)
      · cases i; exact Or.inl e
      · exact Or.inr a
    rw [ite_eq_right h]
    refine ⟨Or.inr,?_⟩
    rintro (⟨⟨i,e⟩,a⟩|a)
    · cases i; subst x; exact False.elim (h a)
    · exact a
  | next l ih =>
    rw [collect]
    have low := ih (fun i => g (lo i)) (collect S l (fun i => g (hi i)) t)
    have high := ih (fun i => g (hi i)) t
    refine low.trans ((show _ ↔ _ from or_congr Iff.rfl high).trans ?_)
    constructor
    · rintro (⟨⟨i,e⟩,a⟩|⟨⟨i,e⟩,a⟩|a)
      · exact .inl ⟨⟨lo i,e⟩,a⟩
      · exact .inl ⟨⟨hi i,e⟩,a⟩
      · exact .inr a
    rintro (⟨⟨i,e⟩,a⟩|a)
    · cases i with
      | lo i => exact .inl ⟨⟨i,e⟩,a⟩
      | hi i => exact .inr (.inl ⟨⟨i,e⟩,a⟩)
    · exact .inr (.inr a)

def tasks (S : V n → Prop) [DecidablePred S] := collect S n id []

theorem requested (S : V n → Prop) [DecidablePred S] (i : V n) :
    scope (tasks S) i ↔ S i ∧ i ≠ z := by
  refine (collected S n id [] i).trans ?_
  exact ⟨fun h => h.elim And.right (fun e => False.elim e),fun h => .inl ⟨⟨i,rfl⟩,h⟩⟩

def attempt {X : Type} (f : Nat → Option X) : Nat → Option X
  | 0 => none
  | l+1 => match f l with
    | some x => some x
    | none => attempt f l

theorem source {X : Type} {f : Nat → Option X} {x : X}
    (h : attempt f m = some x) : ∃ i, i < m ∧ f i = some x := by
  induction m with
  | zero => cases h
  | succ m ih =>
    rw [attempt] at h
    cases e : f m with
    | none =>
      rw [e] at h
      obtain ⟨i,a,b⟩ := ih h
      exact ⟨i,Nat.lt_succ_of_lt a,b⟩
    | some y =>
      rw [e] at h; exact ⟨m,Nat.lt_succ_self _,e.trans h⟩

theorem found {X : Type} (f : Nat → Option X) {i : Nat} (a : i < m) {x : X}
    (h : f i = some x) : ∃ y, attempt f m = some y := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero _ a)
  | succ m ih =>
    rw [attempt]
    cases e : f m with
    | some y => exact ⟨y,rfl⟩
    | none =>
      have ne : i ≠ m := by intro w; subst i; rw [e] at h; cases h
      exact ih (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a) ne)

def paint (f : V n → Nat) (x : V n) (a : Nat) (i : V n) := if i = x then a else f i


/-- Only one fresh colour is tried. Any other unused colour can be
    exchanged with the fresh one, fixing the processed portion. -/
def exchange (a b i : Nat) := if i = a then b else if i = b then a else i

theorem twice (a b i : Nat) : exchange a b (exchange a b i) = i := by
  have u : exchange a b a = b := ite_eq_left rfl
  have v : exchange a b b = a := by
    by_cases e : b = a
    · rw [e]; exact ite_eq_left rfl
    unfold exchange; rw [ite_eq_right e,ite_eq_left rfl]
  by_cases e : i = a
  · rw [e,u,v]
  by_cases t : i = b
  · rw [t,v,u]
  have h : exchange a b i = i := by unfold exchange; rw [ite_eq_right e,ite_eq_right t]
  rw [h,h]

def limit (m fresh : Nat) := if fresh < m then fresh+1 else m
def grow (fresh a : Nat) := if a < fresh then fresh else a+1

theorem growth (fresh a : Nat) : fresh ≤ grow fresh a ∧ a < grow fresh a := by
  unfold grow
  by_cases h : a < fresh
  · rw [ite_eq_left h]; exact ⟨Nat.le_refl _,h⟩
  rw [ite_eq_right h]
  exact ⟨Nat.le_succ_of_le (Nat.le_of_not_lt h),Nat.lt_succ_self _⟩

theorem limited (m fresh : Nat) : limit m fresh ≤ m := by
  unfold limit; by_cases h : fresh < m
  · rw [ite_eq_left h]; exact h
  rw [ite_eq_right h]; exact Nat.le_refl _

theorem normalize {P : V n → Prop} {g : V n → Nat} (p : Legal P m g)
    (x : V n) (q : P x) (fresh : Nat) :
    ∃ h, Legal P m h ∧ h x < limit m fresh ∧ ∀ i, g i < fresh → h i = g i := by
  have l := (p x q).1
  by_cases v : fresh < g x
  · have w := Nat.lt_trans v l
    let h (i : V n) := exchange (g x) fresh (g i)
    refine ⟨h,?_,?_,?_⟩
    · intro i a
      constructor
      · unfold h exchange
        by_cases e : g i = g x
        · rw [ite_eq_left e]; exact w
        rw [ite_eq_right e]
        by_cases e0 : g i = fresh
        · rw [ite_eq_left e0]; exact l
        rw [ite_eq_right e0]; exact (p i a).1
      intro j b eq ne
      have t := congrArg (exchange (g x) fresh) eq
      unfold h at t
      rw [twice,twice] at t
      exact (p i a).2 j b t ne
    · unfold h exchange limit; rw [ite_eq_left w,ite_eq_left rfl]; exact Nat.lt_succ_self _
    · intro i t
      unfold h exchange
      rw [ite_eq_right (Nat.ne_of_lt (Nat.lt_trans t v)),ite_eq_right (Nat.ne_of_lt t)]
  refine ⟨g,p,?_,fun _ _ => rfl⟩
  unfold limit; by_cases u : fresh < m
  · rw [ite_eq_left u]; exact Nat.lt_succ_of_le (Nat.le_of_not_lt v)
  rw [ite_eq_right u]; exact l

def Can (ys : List (V n)) (f : V n → Nat) (x : V n) (a : Nat) :=
  ∀ j, scope ys j → x ≠ j → a = f j → Anti x j

instance canDec (ys : List (V n)) (f : V n → Nat) (x : V n) (a : Nat) :
    Decidable (Can ys f x a) := by unfold Can Anti; infer_instance

theorem extend {ys : List (V n)} {x : V n} {f : V n → Nat} {a : Nat}
    (p : Legal (scope ys) m f) (le : a < m) (ok : Can ys f x a) :
    Legal (scope (x::ys)) m (paint f x a) := by
  have old : ∀ i, scope (x::ys) i → i ≠ x → scope ys i :=
    fun _ h d => Or.resolve_left h d
  intro i b
  constructor
  · unfold paint
    by_cases e : i = x
    · rw [ite_eq_left e]; exact le
    rw [ite_eq_right e]; exact (p i (old i b e)).1
  intro j c eq ne
  unfold paint at eq
  by_cases e : i = x
  · subst i; rw [ite_eq_left rfl,ite_eq_right (Ne.symm ne)] at eq
    exact ok j (old j c (Ne.symm ne)) ne eq
  rw [ite_eq_right e] at eq
  by_cases t : j = x
  · subst j; rw [ite_eq_left rfl] at eq
    exact (ok i (old i b e) (Ne.symm ne) eq.symm).symm
  rw [ite_eq_right t] at eq
  exact (p i (old i b e)).2 j (old j c t) eq ne

def search (m : Nat) :
    List (V n) → List (V n) → (V n → Nat) → Nat → Option (V n → Nat)
  | [], _, f, _ => some f
  | x :: xs, ys, f, fresh => attempt (fun a =>
      if Can ys f x a then search m xs (x::ys) (paint f x a) (grow fresh a)
      else none) (limit m fresh)
def both (xs ys : List (V n)) (i : V n) := scope xs i ∨ scope ys i

theorem moved (x : V n) (xs ys : List (V n)) (i : V n) :
    both (x::xs) ys i ↔ both xs (x::ys) i := by
  change (i = x ∨ inside i xs) ∨ inside i ys ↔ inside i xs ∨ i = x ∨ inside i ys
  exact ⟨fun h => h.elim (fun p => p.elim (fun q => .inr (.inl q)) Or.inl)
    (fun q => .inr (.inr q)),fun h => h.elim (fun q => .inl (.inr q))
    (fun p => p.elim (fun q => .inl (.inl q)) Or.inr)⟩


theorem sound (xs ys : List (V n)) (f g : V n → Nat) (fresh : Nat)
    (p : Legal (scope ys) m f) (e : search m xs ys f fresh = some g) :
    Legal (both xs ys) m g := by
  induction xs generalizing ys f fresh with
  | nil =>
    have d : f = g := Option.some.inj e
    subst g
    exact restrict p (fun _ h => h.elim (fun a => False.elim a) id) (fun _ _ => rfl)
  | cons x xs ih =>
    rw [search] at e
    obtain ⟨a,t,h⟩ := source e
    by_cases u : Can ys f x a
    · rw [ite_eq_left u] at h
      have ok := extend p (Nat.lt_of_lt_of_le t (limited _ _)) u
      exact restrict (ih _ _ _ ok h) (fun i => (moved _ _ _ i).mp) (fun _ _ => rfl)
    rw [ite_eq_right u] at h; cases h

theorem complete (xs ys : List (V n)) (f g : V n → Nat) (fresh : Nat)
    (p : Legal (both xs ys) m g) (e : ∀ i, scope ys i → f i = g i ∧ f i < fresh) :
    ∃ q, search m xs ys f fresh = some q := by
  induction xs generalizing ys f g fresh with
  | nil => exact ⟨f,rfl⟩
  | cons x xs ih =>
    obtain ⟨h,w,a,b⟩ := normalize p x (.inl (Or.inl rfl)) fresh
    have agree (i : V n) (v : scope ys i) : f i = h i := by
      obtain ⟨q,l⟩ := e i v
      exact q.trans (b i (q ▸ l)).symm
    have t : Legal (both xs (x::ys)) m h :=
      restrict w (fun i => (moved _ _ _ i).mpr) (fun _ _ => rfl)
    have d : ∀ i, scope (x::ys) i → paint f x (h x) i = h i ∧
        paint f x (h x) i < grow fresh (h x) := by
      intro i z0
      unfold paint
      by_cases q : i = x
      · rw [ite_eq_left q,q]; exact ⟨rfl,(growth _ _).2⟩
      rw [ite_eq_right q]
      have v : scope ys i := Or.resolve_left z0 q
      exact ⟨agree i v,Nat.lt_of_lt_of_le (e i v).2 (growth _ _).1⟩
    have ok : Can ys f x (h x) := fun i v ne eq =>
      (w x (.inl (Or.inl rfl))).2 i (.inr v) (eq.trans (agree i v)) ne
    obtain ⟨q,c⟩ := ih _ _ _ _ t d
    rw [search]
    apply found _ a (x:=q)
    rw [ite_eq_left ok]
    exact c

end SedenionPG32.CD.Adaptive
