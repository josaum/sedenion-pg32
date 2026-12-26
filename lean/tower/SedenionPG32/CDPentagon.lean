import SedenionPG32.CDNarrow

/- Closed walks of length five cannot occur. In a mixed walk either two
   successive crossings cancel or three successive vertices form a triangle
   after transporting the other layer's edge. -/
set_option backward.isDefEq.respectTransparency false
namespace SedenionPG32.CD.Ratio
open V Adaptive Passes

variable {k n m : Nat} {S : V (stage k) → Prop} [DecidablePred S]

variable {l : Level} {P : V l → Prop}

def NoFive (P : V l → Prop) :=
  ∀ i j t o g, P i → P j → P t → P o → P g →
    Anti i j → Anti j t → Anti t o → Anti o g → Anti g i → False

theorem turnBack (b : TriangleFree P) {i t o g} (a : P t) (d : P o) (e : P g)
    (u : Anti t o) (v : Anti o g) (w : Anti g i) (h : i=t) : False :=
  b t o g a d e u (h ▸ w.symm) v

variable {i j t o g : V (stage k)}

theorem turnLo (a : i ≠ z) (b : j ≠ z) (c : t ≠ z)
    (u : Anti (lo i) (hi j)) (v : Anti (hi j) (lo t)) : lo i = lo t :=
  congrArg lo (((mixed_rigidity a b).mp u).trans ((mixed_rigidity c b).mp v.symm).symm)

theorem turnHi (a : i ≠ z) (b : j ≠ z) (c : t ≠ z)
    (u : Anti (hi i) (lo j)) (v : Anti (lo j) (hi t)) : hi i = hi t :=
  congrArg hi (((mixed_rigidity b a).mp u.symm).symm.trans ((mixed_rigidity b c).mp v))

omit [DecidablePred S] in
theorem bridgeLo (p : Plain S ∧ TriangleFree S) (a : i ≠ z) (b : j ≠ z)
    (c : S t) (d : S o) (e : S g)
    (u : Anti (lo i) (lo j)) (v : Anti (lo j) (hi t)) (w : Anti (hi t) (hi o))
    (x : Anti (hi o) (hi g)) (y : Anti (hi g) (lo i)) : False := by
  have q := (mixed_rigidity b (p.1 _ c)).mp v
  have r := (mixed_rigidity a (p.1 _ e)).mp y.symm
  subst i; subst j
  exact p.2 t o g c d e ((Sparse.upperAnti (p.1 _ c) (p.1 _ d)).mp w)
    (anti_lift.mp u.symm) ((Sparse.upperAnti (p.1 _ d) (p.1 _ e)).mp x)

omit [DecidablePred S] in
theorem bridgeHi (p : Plain S ∧ TriangleFree S) (a : i ≠ z) (b : j ≠ z)
    (c : S t) (d : S o) (e : S g)
    (u : Anti (hi i) (hi j)) (v : Anti (hi j) (lo t)) (w : Anti (lo t) (lo o))
    (x : Anti (lo o) (lo g)) (y : Anti (lo g) (hi i)) : False := by
  have q := (mixed_rigidity (p.1 _ c) b).mp v.symm
  have r := (mixed_rigidity (p.1 _ e) a).mp y
  have h := (Sparse.upperAnti a b).mp u
  subst i; subst j
  exact p.2 t o g c d e (anti_lift.mp w) h.symm (anti_lift.mp x)

theorem twoRowsFive (h : TwoRows k S) : NoFive S := by
  induction k with
  | zero =>
    intro i j t o g a b c d e u v w x y
    have p := twoRowsPlain h
    have tr := twoRowsGraph h
    exact turnBack tr c d e w x y (Decidable.byContradiction fun q =>
      tr i j t a b c u (octonions i t trivial trivial (p i a) (p t c) q) v)
  | succ k ih =>
    have tri := twoRowsGraph h
    rw [TwoRows] at h
    have l := twoRowsPlain h.1
    have r := twoRowsPlain h.2
    have trL := And.intro l (twoRowsGraph h.1)
    have trR := And.intro r (twoRowsGraph h.2)
    intro i j t o g a b c d e u v w x y
    change V (.next (stage k)) at i j t o g
    cases i <;> cases j <;> cases t <;> cases o <;> cases g
    · exact ih h.1 _ _ _ _ _ a b c d e
        (anti_lift.mp u) (anti_lift.mp v)
        (anti_lift.mp w) (anti_lift.mp x) (anti_lift.mp y)
    · exact turnBack tri a b c u v w
        (turnLo (l _ d) (r _ e) (l _ a) x y)
    · exact turnBack tri e a b y u v
        (turnLo (l _ c) (r _ d) (l _ e) w x)
    · exact bridgeHi trL (r _ d) (r _ e) a b c x y u v w
    · exact turnBack tri d e a x y u
        (turnLo (l _ b) (r _ c) (l _ d) v w)
    · exact turnBack tri d e a x y u
        (turnLo (l _ b) (r _ c) (l _ d) v w)
    · exact bridgeHi trL (r _ c) (r _ d) e a b w x y u v
    · exact bridgeLo trR (l _ a) (l _ b) c d e u v w x y
    · exact turnBack tri c d e w x y
        (turnLo (l _ a) (r _ b) (l _ c) u v)
    · exact turnBack tri c d e w x y
        (turnLo (l _ a) (r _ b) (l _ c) u v)
    · exact turnBack tri c d e w x y
        (turnLo (l _ a) (r _ b) (l _ c) u v)
    · exact turnBack tri c d e w x y
        (turnLo (l _ a) (r _ b) (l _ c) u v)
    · exact bridgeHi trL (r _ b) (r _ c) d e a v w x y u
    · exact turnBack tri e a b y u v
        (turnHi (r _ c) (l _ d) (r _ e) w x)
    · exact bridgeLo trR (l _ e) (l _ a) b c d y u v w x
    · exact turnBack tri b c d v w x
        (turnHi (r _ e) (l _ a) (r _ b) y u)
    · exact turnBack tri b c d v w x
        (turnLo (l _ e) (r _ a) (l _ b) y u)
    · exact bridgeHi trL (r _ e) (r _ a) b c d y u v w x
    · exact turnBack tri e a b y u v
        (turnLo (l _ c) (r _ d) (l _ e) w x)
    · exact bridgeLo trR (l _ b) (l _ c) d e a v w x y u
    · exact turnBack tri c d e w x y
        (turnHi (r _ a) (l _ b) (r _ c) u v)
    · exact turnBack tri c d e w x y
        (turnHi (r _ a) (l _ b) (r _ c) u v)
    · exact turnBack tri c d e w x y
        (turnHi (r _ a) (l _ b) (r _ c) u v)
    · exact turnBack tri c d e w x y
        (turnHi (r _ a) (l _ b) (r _ c) u v)
    · exact bridgeHi trL (r _ a) (r _ b) c d e u v w x y
    · exact bridgeLo trR (l _ c) (l _ d) e a b w x y u v
    · exact turnBack tri d e a x y u
        (turnHi (r _ b) (l _ c) (r _ d) v w)
    · exact turnBack tri d e a x y u
        (turnHi (r _ b) (l _ c) (r _ d) v w)
    · exact bridgeLo trR (l _ d) (l _ e) a b c x y u v w
    · exact turnBack tri e a b y u v
        (turnHi (r _ c) (l _ d) (r _ e) w x)
    · exact turnBack tri a b c u v w
        (turnHi (r _ d) (l _ e) (r _ a) x y)
    · exact ih h.2 _ _ _ _ _ a b c d e
        ((Sparse.upperAnti (r _ a) (r _ b)).mp u) ((Sparse.upperAnti (r _ b) (r _ c)).mp v)
        ((Sparse.upperAnti (r _ c) (r _ d)).mp w) ((Sparse.upperAnti (r _ d) (r _ e)).mp x) ((Sparse.upperAnti (r _ e) (r _ a)).mp y)

end SedenionPG32.CD.Ratio
