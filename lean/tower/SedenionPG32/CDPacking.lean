import SedenionPG32.CDThresholds

/- Maximum packings exist by finite elimination. The number of points
   is recorded with an explicit numbering of the selected subtype. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive
attribute [local instance] SedenionPG32.CD.exFin

variable {l : Level} {m n p k : Nat}

def AtMost (S : V l → Prop) (p : Nat) := ∀ n, Packed S n → n ≤ p
def Fits (S : V l → Prop) (p : Nat) := ∃ n, n ≤ p ∧ Covered S n
def Drop (S T : V l → Prop) (i : V l) := S i ∧ ¬ T i
def FreeList (S : V l → Prop) := ∀ i j, S i → S j → i ≠ j → ¬Anti i j
def keep (S : V l → Prop) (i j : V l) := S j ∧ i ≠ j ∧ ¬Anti i j

instance dropDec (S T : V l → Prop) [DecidablePred S] [DecidablePred T] :
    DecidablePred (Drop S T) := by intro i; unfold Drop; infer_instance
instance keepDec (S : V l → Prop) [DecidablePred S] (i : V l) :
    DecidablePred (keep S i) := by intro j; unfold keep Anti; infer_instance

theorem vac (S : V l → Prop) : Packed S 0 :=
  ⟨fun _ => z,fun i => False.elim (Nat.not_lt_zero _ i.isLt),
    fun i => False.elim (Nat.not_lt_zero _ i.isLt)⟩

theorem more (S : V l → Prop) (n : Nat) :
    Packed S (n+1) ↔ ∃ i, S i ∧ i ≠ z ∧ Packed (keep S i) n := by
  constructor
  · rintro ⟨f,a,b⟩
    have h (i : Fin n) : fz ≠ i.succ :=
      fun e => Nat.noConfusion (congrArg Fin.val e)
    exact ⟨f fz,(a fz).1,(a fz).2,fun i => f i.succ,
      fun i => ⟨⟨(a i.succ).1,b _ _ (h i)⟩,(a i.succ).2⟩,
      fun i j ne => b _ _ (fun e => ne (Fin.succ_inj.mp e))⟩
  rintro ⟨i,a,u,f,b,e⟩
  let g : Fin (n+1) → V l
    | ⟨0,_⟩ => i
    | ⟨j+1,h⟩ => f ⟨j,Nat.lt_of_succ_lt_succ h⟩
  refine ⟨g,?_,?_⟩
  · rintro ⟨j,h⟩
    cases j with
    | zero => exact ⟨a,u⟩
    | succ j =>
      have v := b ⟨j,Nat.lt_of_succ_lt_succ h⟩
      exact ⟨v.1.1,v.2⟩
  rintro ⟨x,s⟩ ⟨y,t⟩ d
  cases x with
  | zero =>
    cases y with
    | zero => exact False.elim (d rfl)
    | succ y => exact (b ⟨y,Nat.lt_of_succ_lt_succ t⟩).1.2
  | succ x =>
    let j : Fin n := ⟨x,Nat.lt_of_succ_lt_succ s⟩
    cases y with
    | zero => exact ⟨Ne.symm (b j).1.2.1,fun r => (b j).1.2.2 r.symm⟩
    | succ y => exact e j ⟨y,Nat.lt_of_succ_lt_succ t⟩ (fun r => d (congrArg Fin.succ r))

def packedDecision : (n : Nat) → (S : V l → Prop) → [DecidablePred S] → Decidable (Packed S n)
  | 0, S, _ => isTrue (vac S)
  | n+1, S, _ =>
    let d : ∀ i, Decidable (Packed (keep S i) n) := fun i => packedDecision n (keep S i)
    let t : Decidable (∃ i, S i ∧ i ≠ z ∧ Packed (keep S i) n) :=
      @existsV l _ (fun i => by have := d i; infer_instance)
    match t with
    | isTrue p => isTrue ((more S n).mpr p)
    | isFalse p => isFalse (fun h => p ((more S n).mp h))

theorem peak {S : V l → Prop} [DecidablePred S] (h : AtMost S p) : ∃ a, Maximum S a := by
  induction p with
  | zero => exact ⟨0,vac S,h⟩
  | succ p ih =>
    cases packedDecision (p+1) S with
    | isTrue t => exact ⟨_,t,h⟩
    | isFalse t =>
      exact ih (fun i x => Nat.le_of_lt_succ
        (Nat.lt_of_le_of_ne (h i x) (fun e => t (by rw [← show i = p+1 from e]; exact x))))

theorem existsBoth (k : Nat) (S : V (stage k) → Prop) [DecidablePred S] :
    ∃ n m, Minimum S n ∧ Maximum S m := by
  have a := (planSpec k S).2
  obtain ⟨b,h⟩ := peak (S:=S) (p:=(plan k S).1) (fun _ t => weak t a.1)
  exact ⟨_,b,a,h⟩

def setSize (T : V l → Prop) [DecidablePred T] := vSum (fun i => GL.bit (T i))

theorem hasSize (T : V l → Prop) [DecidablePred T] :
    Size {i // T i} (setSize T) := by
  have s := dependent_count (fun i => GL.Mark (T i)) (fun i => GL.bit (T i))
    (fun _ => GL.bit_count _)
  refine s.via (fun i => ⟨i.val,(),i.property⟩)
    (fun _ _ h => Subtype.ext (congrArg Sigma.fst h)) ?_
  rintro ⟨i,⟨x,h⟩⟩
  cases x; exact ⟨⟨i,h⟩,rfl⟩

theorem onSet {T S : V l → Prop} (s : Size {i // T i} n) (d : FreeList T)
    (e : ∀ i, T i → S i ∧ i ≠ z) : Packed S n := by
  obtain ⟨f,a⟩ := enumerate s
  have ne (i j) (w : i ≠ j) : (f i).val ≠ (f j).val := fun h => w (a i j (Subtype.ext h))
  exact ⟨fun i => (f i).val,fun i => e _ (f i).property,
    fun i j w => ⟨ne i j w,d _ _ (f i).property (f j).property (ne i j w)⟩⟩

def Listed (T S : V l → Prop) (n : Nat) :=
  Size {i // T i} n ∧ FreeList T ∧ ∀ i, T i → S i ∧ i ≠ z

theorem asSet {S : V l → Prop} (q : Packed S n) :
    ∃ (T : V l → Prop) (_ : DecidablePred T), Listed T S n := by
  obtain ⟨f,a,b⟩ := q
  let T := fun i => ∃ j, f j = i
  have t : DecidablePred T := by intro i; unfold T; infer_instance
  refine ⟨T,t,?_,?_,?_⟩
  · let g (i) : {x // T x} := ⟨f i,i,rfl⟩
    obtain ⟨v,h⟩ := hasSize T
    have x : n ≤ setSize T := compare (finSize n) ⟨v,h⟩ g (by
      intro i j r
      by_cases p : i = j
      · exact p
      exact False.elim ((b i j p).1 (congrArg Subtype.val r)))
    have y : setSize T ≤ n := weak (onSet (T:=T) (S:=T) ⟨v,h⟩
      (by rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ ne; exact (b i j (fun e => ne (congrArg f e))).2)
      (by rintro _ ⟨i,rfl⟩; exact ⟨⟨i,rfl⟩,(a i).2⟩))
      ⟨Fin n,finSize _,fun i u => f i = u,
       fun i => Real.sufficient _ (fun _ _ r s _ _ ne => False.elim (ne (r.symm.trans s))),
       fun _ e _ => e⟩
    exact (Nat.le_antisymm y x) ▸ (show Size {i // T i} (setSize T) from ⟨v,h⟩)
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ ne
    exact (b i j (fun e => ne (congrArg f e))).2
  rintro _ ⟨i,rfl⟩; exact a i

end SedenionPG32.CD.Ratio
