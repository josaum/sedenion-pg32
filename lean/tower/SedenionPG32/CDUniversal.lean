import SedenionPG32.SparseDistribution
import SedenionPG32.CDRealOrbits
import SedenionPG32.CDDistribution
import SedenionPG32.CDLines
import SedenionPG32.CDMasks

-- Recursive index families reduce across stages during elaboration.
set_option backward.isDefEq.respectTransparency false

namespace SedenionPG32.CD
abbrev ℝ := Real

namespace Universal
open GL Incidence

abbrev Support (k : Nat) := V (stage k) → Prop
def FreeCell (k : Nat) (S : Support k) :=
  Closed S ∧ Active S ∧ Real.Free false S ∧ Real.Free true S

def Classifies (k : Nat) (S : Support k) (u : Label k) :=
  ∃ c : Cell k, (∀ i, S i ↔ cell k c i) ∧ label k c = u

def Related (k : Nat) (S T : Support k) : Prop :=
  ∃ g : GL, ∀ i, S i ↔ T (g.act k i)

def Joined (k : Nat) (i j : V (stage k)) : Prop :=
  ∃ S : Support k, Nonempty (DecidablePred S) ∧ FreeCell k S ∧ S i ∧ S j

variable {k : Nat} {S T : Support k} {u v : Label k}

theorem real_codes (k : Nat) (c : Cell k) : FreeCell k (cell k c) := by
  obtain ⟨cl,a,h⟩ := cell_sound k c
  exact ⟨cl,a,(Real.free_iff _ _).mpr h,(Real.free_iff _ _).mpr h⟩

theorem Classifies.valid (h : Classifies k S u) : FreeCell k S := by
  obtain ⟨c,e,_⟩ := h
  obtain ⟨cl,⟨x,a,d⟩,ok⟩ := cell_sound k c
  have q : Compatible S := compatible_mono (fun i => (e i).mp) ok
  exact ⟨fun i j p r => (e _).mpr (cl i j ((e i).mp p) ((e j).mp r)),
    ⟨x,(e x).mpr a,d⟩,(Real.free_iff _ _).mpr q,(Real.free_iff _ _).mpr q⟩

theorem Classifies.unique (h : Classifies k S u) (p : Classifies k S v) : u = v := by
  obtain ⟨a,e,r⟩ := h
  obtain ⟨b,f,s⟩ := p
  have t := cell_distinct k a b (fun i => (e i).symm.trans (f i))
  exact r.symm.trans ((congrArg (label k) t).trans s)

theorem classify (k : Nat) (S : Support k) [DecidablePred S] :
    FreeCell k S ↔ ∃ u, Classifies k S u ∧ ∀ v, Classifies k S v → v = u := by
  constructor
  · rintro ⟨cl,a,f,_⟩
    obtain ⟨c,e⟩ := cell_complete k S cl a ((Real.free_iff _ _).mp f)
    have h : Classifies k S (label k c) := ⟨c,e,rfl⟩
    exact ⟨_,h,fun _ p => p.unique h⟩
  · rintro ⟨_,h,_⟩; exact h.valid

theorem orbit_iff (p : Classifies k S u) (q : Classifies k T v) :
    Related k S T ↔ u = v := by
  obtain ⟨a,h,r⟩ := p
  obtain ⟨b,e,t⟩ := q
  subst u; subst v
  apply Iff.trans _ (orbits k a b)
  constructor
  · rintro ⟨g,m⟩; exact ⟨g,fun i => (h i).symm.trans ((m i).trans (e _))⟩
  · rintro ⟨g,m⟩; exact ⟨g,fun i => (h i).trans ((m i).trans (e _).symm)⟩

theorem joined_iff (k : Nat) (i j : V (stage k)) : Joined k i j ↔ Adj k i j := by
  constructor
  · rintro ⟨S,⟨d⟩,⟨cl,_,f,_⟩,p,q⟩
    letI := d
    obtain ⟨b,t⟩ := (Real.free_cells false k S cl).mp f
    exact ⟨b,t _ p,t _ q⟩
  · rintro ⟨b,p,q⟩
    obtain ⟨x,_,h,_,a,_⟩ := wide k b
    have t := blocks_compatible k b
    exact ⟨carrier k b,⟨carrier_dec k b⟩,
      ⟨closed_block k b,⟨x,h,a⟩,(Real.free_iff _ _).mpr t,(Real.free_iff _ _).mpr t⟩,p,q⟩

theorem rigidity (k : Nat) (f r : V (stage k) → V (stage k))
    (lin : ∀ x y, f (x ⊹ y) = f x ⊹ f y)
    (left : ∀ x, r (f x) = x) (right : ∀ x, f (r x) = x) :
    (∀ x y, Joined k x y ↔ Joined k (f x) (f y)) ↔
    ∃ a : Frame, (∀ x, f x = (matrix a).act k x) ∧
      ∀ b : Frame, (∀ x, f x = (matrix b).act k x) → b = a := by
  constructor
  · intro h
    let s : Symmetry k := ⟨f,r,lin,left,right,fun x y =>
      (joined_iff k x y).symm.trans ((h x y).trans (joined_iff _ _ _))⟩
    obtain ⟨a,e⟩ := (GL.order k).2.1 s
    exact ⟨a,e,fun b p => (GL.order k).2.2 b a (fun x => (p x).symm.trans (e x))⟩
  · rintro ⟨a,e,_⟩ x y
    rw [e x,e y]
    exact (joined_iff k x y).trans (((Symmetry.lift (matrix a) k).adj x y).trans
       (joined_iff k _ _).symm)

theorem realized (k : Nat) (u : Label k) :
    ∃ c : Cell k, FreeCell k (cell k c) ∧ Classifies k (cell k c) u := by
  obtain ⟨c,e⟩ := onto k u
  exact ⟨c,real_codes k c,c,fun _ => Iff.rfl,e⟩

/-- Universal statement. All types being counted are explicit finite codes.
    Theorems classify, orbit_iff, realized and cell_distinct identify their meaning. -/
theorem universal (k : Nat) :
    (∀ (S : Support k) [DecidablePred S], FreeCell k S ↔
       ∃ t, Classifies k S t ∧ ∀ v, Classifies k S v → v = t) ∧
    (∀ (S T : Support k) u v, Classifies k S u → Classifies k T v →
       (Related k S T ↔ u = v)) ∧
    (∀ t : Label k, ∃ c : Cell k, FreeCell k (cell k c) ∧ Classifies k (cell k c) t) ∧
    (∀ t : Label k, Fiber (label k) t (mult k t) ∧ (mult k t = 1 ∨ mult k t = 7)) ∧
    Size (Cell k) (2^(k+3+1) - (k+3) + 2) ∧
    Size (Label k) (2^(k+2) - (k+3) + 2) ∧
    Size (Slice (mult k) 1) (2^(k+1)-(k+1)) ∧
    Size (Slice (mult k) 7) (2^(k+1)) ∧
    Size Frame 168 :=
  ⟨fun S _ => classify k S,fun _ _ _ _ => orbit_iff,realized k,
   fun t => ⟨fibers k t,one_seven k t⟩,(census k).1,count k,fixed_count k,seven_count k,frame_count⟩

theorem check_real (n m : Nat) : checkCell n m = true ↔
    proper n m ∧ Closed (supported n m) ∧ Real.Free false (supported n m) ∧
      Real.Free true (supported n m) := by
  apply Iff.trans (check_spec Int n m)
  constructor
  · rintro ⟨p,c,h⟩
    have t := (CD.free_iff _ _).mp h
    exact ⟨p,c,(Real.free_iff _ _).mpr t,(Real.free_iff _ _).mpr t⟩
  · rintro ⟨p,c,h,_⟩; exact ⟨p,c,(CD.free_iff _ _).mpr ((Real.free_iff _ _).mp h)⟩

end Universal
end SedenionPG32.CD

namespace SedenionPG32.CD.Universal

theorem real_orbits (k : Nat) (S : Support k) [DecidablePred S] :
    (Closed S ∧ Active S ∧ Real.TwoSided S) ↔
      ∃ u, Classifies k S u ∧ ∀ v, Classifies k S v → v = u := by
  apply Iff.trans _ (classify k S)
  constructor
  · rintro ⟨cl,a,h⟩
    have t := (Real.two_sided S).mp h
    exact ⟨cl,a,(Real.free_iff _ _).mpr t,(Real.free_iff _ _).mpr t⟩
  · rintro ⟨cl,a,h,_⟩
    exact ⟨cl,a,(Real.two_sided S).mpr ((Real.free_iff _ _).mp h)⟩

theorem real_orbit_iff (k : Nat) (S T : Support k) [DecidablePred S] [DecidablePred T]
    (a : Closed S ∧ Active S ∧ Real.TwoSided S) (b : Closed T ∧ Active T ∧ Real.TwoSided T) :
    Related k S T ↔ ∃ u, Classifies k S u ∧ Classifies k T u := by
  obtain ⟨x,p,_⟩ := (real_orbits k S).mp a
  obtain ⟨y,q,_⟩ := (real_orbits k T).mp b
  constructor
  · intro h; have e := (orbit_iff p q).mp h; subst y; exact ⟨x,p,q⟩
  · rintro ⟨u,h,g⟩; exact (orbit_iff h g).mpr rfl

end SedenionPG32.CD.Universal
