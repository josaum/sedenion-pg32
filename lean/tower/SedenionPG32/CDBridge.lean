import SedenionPG32.CDPacking

/- A bridge label can serve both lifts of a single projection. All other
   labels are local to one side. The root can use any live label. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive

variable {k m n p t : Nat} {l : Level}

def Across (P Q : V l → Prop) (p : Nat) :=
  ∀ (R U : V l → Prop) (x y : Nat),
    (∀ i, R i → P i) → (∀ i, U i → Q i) →
    (∀ i, i ≠ z → R i → U i → False) → Packed R x → Packed U y → x+y ≤ p

theorem reverse {P Q : V l → Prop} (h : Across P Q p) : Across Q P p := by
  intro R U x y a b e r u
  rw [Nat.add_comm]; exact h U R y x b a (fun i d v w => e i d w v) u r

theorem coupled {S : V (.next (stage k)) → Prop} (h : AtMost S p) :
    Across (left S) (right S) p := by
  intro R U x y a b e r u
  let D : V (.next (stage k)) → Prop
    | lo i => R i
    | hi i => U i
  apply h
  have g : ∀ i, D i → S i := by
    intro i; cases i with
    | lo j => exact a j
    | hi j => exact b j
  exact packedSub g (joinPack (S:=D) e r u)

theorem residual {P Q T : V l → Prop} (h : Across P Q p) (t : Listed T P m)
    {q : Nat} (d : p ≤ m+q) : AtMost (Drop Q T) q := by
  intro n b
  apply cutLeft (x:=m)
  exact Nat.le_trans (h T (Drop Q T) m n (fun i a => (t.2.2 i a).1)
    (fun _ w => w.1) (fun _ _ a b => b.2 a)
    (onSet t.1 t.2.1 (fun i a => ⟨a,(t.2.2 i a).2⟩)) b) d

def Bridge (P Q : V l → Prop) (p : Nat) :=
  ∃ (T : V l → Prop) (_ : DecidablePred T) (r m n : Nat), Size {i // T i} r ∧
    Fits (Drop P T) m ∧ Fits (Drop Q T) n ∧ m+n+r ≤ p

theorem swap {P Q : V l → Prop} (h : Bridge P Q p) : Bridge Q P p := by
  obtain ⟨T,d,r,m,n,s,a,b,e⟩ := h
  exact ⟨T,d,r,n,m,s,b,a,by rw [Nat.add_comm n m]; exact e⟩

theorem shrink {S T : V l → Prop} (a : Fits S p) (d : ∀ i, T i → S i) : Fits T p := by
  obtain ⟨x,h,X,s,C,w,v⟩ := a
  exact ⟨x,h,X,s,C,w,fun i q => v i (d i q)⟩

theorem separate {P Q : V l → Prop} (a : Fits P m) (b : Fits Q n) (h : m+n ≤ p) :
    Bridge P Q p :=
  ⟨fun _ => False,fun _ => isFalse id,0,m,n,
    ⟨fun _ => 0,fun i => False.elim i.property,fun i => False.elim i.property,
      fun _ q => False.elim (Nat.not_lt_zero _ q)⟩,
    shrink a (fun _ t => t.1),shrink b (fun _ t => t.1),h⟩

def column (u : V (stage k)) : V (.next (stage k)) → Prop
  | lo i => i = u
  | hi i => i = u ∨ i = z

instance colDec (u : V (stage k)) : DecidablePred (column u) := by
  intro i; cases i with
  | lo v => exact decEq v u
  | hi v => exact instDecidableOr (p:=v=u) (q:=v=z)

theorem columnFree (u : V (stage k)) : Real.TwoSided (column u) := by
  apply Real.sufficient
  apply (Sparse.split _).mpr
  refine ⟨fun _ _ a b _ _ d => False.elim (d ((show _ = u from a).trans (Eq.symm b))),?_,?_⟩
  · intro i j a b x y d
    exact False.elim (d (((show i = u ∨ i = z from a).resolve_right x).trans
      ((show j = u ∨ j = z from b).resolve_right y).symm))
  intro i j a b _ v
  exact (show i = u from a).trans ((show j = u ∨ j = z from b).resolve_right v).symm

def rest (S : V (.next l) → Prop) (T : V l → Prop) : V (.next l) → Prop
  | lo i => Drop (left S) T i
  | hi i => Drop (right S) T i

instance restDec (S : V (.next l) → Prop) (T : V l → Prop) [DecidablePred S]
    [DecidablePred T] : DecidablePred (rest S T) := by
  intro i; cases i with
  | lo v => exact dropDec (left S) T v
  | hi v => exact dropDec (right S) T v

theorem fromBridge {S : V (.next (stage k)) → Prop} [DecidablePred S]
    (pos : 1 ≤ p) (h : Bridge (left S) (right S) p) : Fits S p := by
  obtain ⟨T,d,r,x,y,s,⟨m,a,c⟩,⟨n,b,e⟩,q⟩ := h
  have cost := Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add a b) r) q
  by_cases w : 0 < m+n
  · obtain ⟨X,u,C,j,t⟩ := joinCover (S:=rest S T) c e w
    let g : {i // T i} → V (.next (stage k)) → Prop := fun i => column i.val
    refine ⟨_,cost,X ⊕ {i // T i},u.sum s,Sum.elim C g,?_,?_⟩
    · rintro (i|i)
      · exact j i
      exact columnFree i.val
    intro x0; cases x0 <;> rename_i i <;> intro f z0
    · by_cases v : T i
      · exact ⟨.inr ⟨i,v⟩,rfl⟩
      obtain ⟨a0,b0⟩ := t (lo i) ⟨f,v⟩ z0
      exact ⟨.inl a0,b0⟩
    by_cases v : T i
    · exact ⟨.inr ⟨i,v⟩,Or.inl rfl⟩
    obtain ⟨a0,b0⟩ := t (hi i) ⟨f,v⟩ z0
    exact ⟨.inl a0,b0⟩
  have no : ¬Active (Drop (left S) T) ∧ ¬Active (Drop (right S) T) := by
    have aux {P : V (stage k) → Prop} [DecidablePred P] {m : Nat} (g : Covered P m)
        (u : Active P) : 0 < m := Nat.lt_of_lt_of_le (bitPos u) (weak (packOne P) g)
    exact ⟨fun f => w (Nat.lt_of_lt_of_le (aux c f) (Nat.le_add_right _ _)),
      fun f => w (Nat.lt_of_lt_of_le (aux e f) (Nat.le_add_left _ _))⟩
  by_cases r0 : 0 < r
  · obtain ⟨i,_⟩ := enumerate s
    refine ⟨r,Nat.le_trans (Nat.le_add_left _ _) cost,{j // T j},s,
      fun j => column j.val,fun _ => columnFree _,?_⟩
    intro x0; cases x0 <;> rename_i j <;> intro f z0
    · by_cases v : T j
      · exact ⟨⟨j,v⟩,rfl⟩
      exact False.elim (no.1 ⟨j,⟨f,v⟩,fun u => z0 (congrArg lo u)⟩)
    by_cases d0 : j = z
    · exact ⟨i ⟨0,r0⟩,Or.inr d0⟩
    by_cases v : T j
    · exact ⟨⟨j,v⟩,Or.inl rfl⟩
    exact False.elim (no.2 ⟨j,⟨f,v⟩,d0⟩)
  have empty (i) : ¬ T i := by
    intro v
    obtain ⟨_,g⟩ := s
    exact r0 (Nat.zero_lt_of_lt (g.lt ⟨i,v⟩))
  have only : ¬(Active (left S) ∨ Active (right S)) := by
    rintro (⟨i,u,v⟩|⟨i,u,v⟩)
    · exact no.1 ⟨i,⟨u,empty i⟩,v⟩
    exact no.2 ⟨i,⟨u,empty i⟩,v⟩
  exact ⟨1,pos,Fin 1,finSize _,fun _ => column z,fun _ => columnFree _,
    fun _ u v => ⟨fz,by rw [rootOnly only u v]; exact Or.inr rfl⟩⟩

end SedenionPG32.CD.Ratio
