import SedenionPG32.CDWire

/- Two families of equal-format signed tensors with the same identity
   blocks on all cuts, despite a factor four between minimum pass counts. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive Passes

variable {k n m : Nat} {S : V (stage k) → Prop} [DecidablePred S]

def easy (i : V (stage 2)) := band 2 z i ∧ i ≠ z

instance easyDec : DecidablePred easy := by intro i; unfold easy; infer_instance

theorem easyOpt : Minimum easy 1 ∧ Maximum easy 1 := by
  have c : Covered easy 1 :=
    oneClass (compatible_mono (fun _ a => a.1) (band_compatible 2 z))
  have p := packOne easy
  have v : GL.bit (Active easy) = 1 := by unfold Active easy band; decide +kernel
  rw [v] at p
  exact ⟨⟨c,fun _ => weak p⟩,p,fun _ a => weak a c⟩

theorem sizes32 :
    Blocks easy 7 ∧ Blocks (demand 0) 7 ∧
    (Minimum easy 1 ∧ Maximum easy 1) ∧ (Minimum (demand 0) 4 ∧ Maximum (demand 0) 3) := by
  have q : setSize easy = 7 := by decide +kernel
  exact ⟨signedBlocks (q ▸ hasSize easy),signedBlocks (demandSize 0),easyOpt,gap 0⟩

theorem stackCount {l : Level} {P Q : V l → Prop} [DecidablePred P] [DecidablePred Q]
    (p : Plain P) (q : Plain Q) :
    setSize (stack P Q) = setSize P + setSize Q := by
  have g : setSize (stack P Q) = setSize (left (stack P Q)) + setSize (right (stack P Q)) := rfl
  rw [g]
  have h : setSize (left (stack P Q)) = setSize P :=
    Sparse.Action.sum_eq (fun i => bitEq ⟨fun u => u.1,fun u => ⟨u,p i u⟩⟩)
  have j : setSize (right (stack P Q)) = setSize Q :=
    Sparse.Action.sum_eq (fun i => bitEq ⟨fun u => u.1,fun u => ⟨u,q i u⟩⟩)
  rw [h,j]

theorem stackPlain {l : Level} (P Q : V l → Prop) : Plain (stack P Q) := by
  intro i t
  cases i with
  | lo i => exact lo_ne t.2
  | hi i => exact hi_ne _

theorem repeatCount (p : Plain S) (r : Nat) (b : Bool) :
    Plain (repeatSet S r b) ∧ setSize (repeatSet S r b) = setSize S * 2^r := by
  induction r generalizing b with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one]
    have q : Plain (fun _ : V (stage k) => False) := fun _ t => False.elim t
    have v : setSize (fun _ : V (stage k) => False) = 0 :=
      Sparse.Action.sum_zero (fun _ => rfl)
    cases b
    · exact ⟨stackPlain _ _,(stackCount p q).trans (by rw [v,Nat.add_zero])⟩
    exact ⟨stackPlain _ _,(stackCount q p).trans (by rw [v,Nat.zero_add])⟩
  | succ r ih =>
    refine ⟨stackPlain _ _,(stackCount (ih b).1 (ih (!b)).1).trans ?_⟩
    rw [(ih b).2,(ih (!b)).2,dbl,Nat.mul_add]

theorem repeatBlocks (p : Plain S) (c : Blocks S m) (r : Nat) :
    Blocks (repeatSet S r false) (m*2^r) := by
  have q : setSize S = m := Nat.le_antisymm
    (Adaptive.compare (hasSize S) c.1 (fun i => i) (fun _ _ u => u))
    (Adaptive.compare c.1 (hasSize S) (fun i => i) (fun _ _ u => u))
  have size := (repeatCount p r false).2
  rw [q] at size
  apply signedBlocks
  rw [← size]
  exact hasSize _

theorem sameCuts (r : Nat) :
    ∃ P Q : V (stage (3+r)) → Prop, Blocks P (7*2^r) ∧ Blocks Q (7*2^r) ∧
      (Minimum P (2^r) ∧ Maximum P (2^r)) ∧
      (Minimum Q (4*2^r) ∧ Maximum Q (3*2^r)) := by
  obtain ⟨a,b,t,u⟩ := sizes32
  have p : Plain easy := fun _ e => e.2
  have q : Plain (demand 0) := twoRowsPlain (demandThin 0)
  have g := amplify t.1 t.2 r false
  rw [Nat.one_mul] at g
  exact ⟨_,_,repeatBlocks p a r,repeatBlocks q b r,g,amplify u.1 u.2 r false⟩

end SedenionPG32.CD.Ratio
