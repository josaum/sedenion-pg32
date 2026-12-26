import SedenionPG32.SparseFibers
import SedenionPG32.CDDenseProduct

-- Recursive index families reduce across stages during elaboration.
set_option backward.isDefEq.respectTransparency false

namespace SedenionPG32.CD.Sparse.Action
def orbitCount : Nat → Nat
  | 0 => 9
  | k+1 =>
    let b := orbitCount k + (orbitCount k + (2^(k+1)-1))
    1 + (b+b)

/-- Size is a bijective numbering, not a bound. -/
theorem count (k : Nat) : Size (Label k) (orbitCount k) := by
  induction k with
  | zero => exact ⟨@Fin.val 9,fun i => i.isLt,fun _ _ e => Fin.ext e,fun i h => ⟨⟨i,h⟩,rfl⟩⟩
  | succ k ih =>
    have b := ih.sum (ih.sum (GL.short_nonzero (k+1)))
    exact (count_blocks 0).sum (b.sum b)

theorem recStep (k : Nat) : orbitCount (k+1) + 1 = 4 * orbitCount k + 2^(k+1+1) := by
  have h : orbitCount k + (orbitCount k + (2^(k+1)-1)) + 1 =
      (orbitCount k+orbitCount k) + 2^(k+1) := by
    rw [← Nat.add_assoc, Nat.add_assoc _ (2^(k+1)-1) 1, restore (Nat.two_pow_pos _)]
  rw [orbitCount, pad, h, diamond, four, dbl (k+1)]

theorem shift (k : Nat) :
    (orbitCount (k+1) + 2^(k+1+1)) + 1 = 4 * (orbitCount k + 2^(k+1)) := by
  rw [Nat.add_right_comm, recStep, Nat.add_assoc, Nat.mul_add, dbl (k+1), four (2^(k+1))]

theorem formula (k : Nat) : 3 * (orbitCount k + 2^(k+1)) = 32 * 4^k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    apply unadd _ _ 3
    change 3 * (orbitCount (k+1) + 2^(k+1+1)) + 3 = 32 * 4^(k+1) + 1 + 3
    rw [← Nat.mul_succ, Nat.succ_eq_add_one (orbitCount (k+1) + 2^(k+1+1)), shift k, timesFour, ih, Nat.mul_add 4 _ 1, Nat.pow_succ,
      Nat.mul_comm (4^k) 4, timesFour, Nat.add_assoc _ 1 3]


theorem examples :
    (orbitCount 0,orbitCount 1,orbitCount 2,orbitCount 3,orbitCount 4) = (9,39,163,667,2699) ∧
    (tally 0,tally 1,tally 2,tally 3,tally 4) = (127,523,2123,8555,34347) := by decide +kernel

def FreeSupport (k : Nat) (S : Pred k) :=
  Active S ∧ Real.DenseFree false S ∧ Real.DenseFree true S

def Classifies (k : Nat) (S : Pred k) (u : Label k) :=
  ∃ c : Code k, Same S (axes k c) ∧ label k c = u

variable {k : Nat} {S T : Pred k} {u v : Label k}

theorem Classifies.unique (p : Classifies k S u) (q : Classifies k S v) : u = v := by
  obtain ⟨a,h,e⟩ := p; obtain ⟨b,g,t⟩ := q
  have d := uniqueCode k a b (fun i x => (h i x).symm.trans (g i x))
  exact e.symm.trans ((congrArg (label k) d).trans t)

theorem classify (k : Nat) (S : Pred k) [d : DecidablePred S] :
    FreeSupport k S ↔ ∃ u, Classifies k S u ∧ ∀ v, Classifies k S v → v = u := by
  constructor
  · rintro ⟨a,h,_⟩
    have b := (Real.free_iff _ _).mp ((Real.dense_iff _ _).mp h)
    obtain ⟨c,e⟩ := cover k S d a b
    have p : Classifies k S (label k c) := ⟨c,e,rfl⟩
    exact ⟨_,p,fun _ q => q.unique p⟩
  · rintro ⟨_,⟨c,e,_⟩,_⟩
    obtain ⟨⟨i,p,b⟩,a⟩ := codeSound k c
    have h := transfer e a
    exact ⟨⟨i,(e i b).mpr p,b⟩,(Real.dense_iff _ _).mpr ((Real.free_iff _ _).mpr h),
      (Real.dense_iff _ _).mpr ((Real.free_iff _ _).mpr h)⟩

theorem orbit_iff (p : Classifies k S u) (q : Classifies k T v) :
    Orbit S T ↔ u = v := by
  obtain ⟨a,h,r⟩ := p; obtain ⟨b,e,t⟩ := q
  subst u; subst v
  apply Iff.trans _ (orbits k a b)
  constructor
  · rintro ⟨g,m⟩
    exact ⟨g,fun i d => (h i d).symm.trans ((m i d).trans (e _ (g.nz d)))⟩
  · rintro ⟨g,m⟩
    exact ⟨g,fun i d => (h i d).trans ((m i d).trans (e _ (g.nz d)).symm)⟩

@[instance_reducible]
def axesDec : (k : Nat) → (c : Code k) → DecidablePred (axes k c)
  | 0, c => fun i => by change Decidable (raw c.val i); unfold raw; infer_instance
  | k+1, c => by
    have bodies : ∀ q : Part k, (DecidablePred (L q) × DecidablePred (R q)) := by
      intro q; rcases q with a|a|a
      · exact ⟨axesDec k a,fun _ => isFalse id⟩
      · exact ⟨fun _ => isFalse id,axesDec k a⟩
      · exact ⟨fun i => decEq i a.val,fun i => decEq i a.val⟩
    have p : ∀ (A B : Pred k), DecidablePred A → DecidablePred B →
        ∀ b, DecidablePred (place A B b) := by
      intro A B a d b i
      cases i with
      | lo i => exact a i
      | hi i =>
        rw [place]
        by_cases e : i = z
        · rw [ite_eq_left e]; infer_instance
        · rw [ite_eq_right e]; exact d i
    change Layer k (Code k) at c
    rcases c with _|q|q
    · exact p blank blank (fun _ => isFalse id) (fun _ => isFalse id) true
    · exact p _ _ (bodies q).1 (bodies q).2 false
    · exact p _ _ (bodies q).1 (bodies q).2 true

theorem realized (k : Nat) (u : Label k) :
    ∃ c : Code k, FreeSupport k (axes k c) ∧ Classifies k (axes k c) u := by
  obtain ⟨c,e⟩ := onto k u
  letI := axesDec k c
  have a : Classifies k (axes k c) u := ⟨c,fun _ _ => Iff.rfl,e⟩
  exact ⟨c,(classify _ _).mpr ⟨_,a,fun _ p => p.unique a⟩,a⟩

/-- No XOR closure, no equality test on real coefficients, either side of the product. -/
theorem universal (k : Nat) :
    (∀ (S : Pred k) [DecidablePred S], FreeSupport k S ↔
       ∃ t, Classifies k S t ∧ ∀ v, Classifies k S v → v = t) ∧
    (∀ (S T : Pred k) u v, Classifies k S u → Classifies k T v →
       (Orbit S T ↔ u = v)) ∧
    (∀ t : Label k, ∃ c : Code k, FreeSupport k (axes k c) ∧ Classifies k (axes k c) t) ∧
    (∀ t : Label k, GL.Fiber (label k) t (width k t) ∧ Allowed (width k t)) ∧
    Size (Code k) (tally k) ∧ Size (Label k) (orbitCount k) ∧
    (tally (k+1) + 1 = 4 * tally k + 2^(k+3+1)) ∧
    (orbitCount (k+1) + 1 = 4 * orbitCount k + 2^(k+1+1)) ∧
    (3 * (orbitCount k + 2^(k+1)) = 32 * 4^k + 1) :=
  ⟨fun S _ => classify k S,fun _ _ _ _ => orbit_iff,realized k,
   fun t => ⟨fibers k t,sizes k t⟩,number k,count k,Sparse.recStep k,recStep k,formula k⟩

end SedenionPG32.CD.Sparse.Action
