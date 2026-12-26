import SedenionPG32.CDCauchy
namespace SedenionPG32.CD.Real
open Q

def Cauchy (f : Nat → Real) (m : Nat → Nat) :=
  ∀ k i j, m k ≤ i → m k ≤ j → Approx k (f i) (f j)
def Tends (f : Nat → Real) (x : Real) := ∀ k, ∃ n, ∀ i, n ≤ i → Approx k (f i) x

def sample (x : Real) (i : Nat) := x.val (x.mu i)
theorem density (x : Real) (k : Nat) : Approx k x (rat (sample x k)) :=
  ⟨x.mu k,fun i h => x.reg k i _ h (Nat.le_refl _)⟩

theorem point_near {x y : Real} {k i j : Nat} (h : Approx (k+k+(k+k)) x y)
    (a : k+k+(k+k) ≤ i) (b : k+k+(k+k) ≤ j) :
    Near k (sample x i) (sample y j) := by
  obtain ⟨m,t⟩ := h
  let l := m + (x.mu i + y.mu j)
  have e : x.mu i ≤ l := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have f : y.mu j ≤ l := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)
  exact triangle ((x.reg i _ l (Nat.le_refl _) e).weaken (Nat.le_trans (Nat.le_add_right _ _) a))
    (triangle (t l (Nat.le_add_right _ _)) ((y.reg j l _ f (Nat.le_refl _)).weaken b))

def limit (f : Nat → Real) (m : Nat → Nat) (h : Cauchy f m) : Real where
  val i := sample (f (acc m i)) i
  mu k := k+k+(k+k)
  reg _ _ _ a b := point_near (h _ _ _ (dominates m _ _ a) (dominates m _ _ b)) a b

theorem complete (f : Nat → Real) (m : Nat → Nat) (h : Cauchy f m) :
    Tends f (limit f m h) := by
  intro k
  let t := k+k
  let r := t+t+(t+t)
  refine ⟨m r,fun i p => ⟨r + (f i).mu r,fun j q => ?_⟩⟩
  have e : r ≤ j := Nat.le_trans (Nat.le_add_right _ _) q
  have u : m r ≤ acc m j := dominates m _ _ e
  have g : Near t ((f i).val j) (sample (f i) r) :=
    ((f i).reg r _ _ (Nat.le_trans (Nat.le_add_left _ _) q) (Nat.le_refl _)).weaken
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  exact triangle g (point_near (h r i _ p u) (Nat.le_refl _) e)

theorem unique_limit {f : Nat → Real} {x y : Real} (p : Tends f x) (q : Tends f y) :
    x ≈ᵣ y := by
  intro k
  obtain ⟨n,u⟩ := p (k+k)
  obtain ⟨m,v⟩ := q (k+k)
  exact (u (n+m) (Nat.le_add_right _ _)).symm.chain (v _ (Nat.le_add_left _ _))

end SedenionPG32.CD.Real
