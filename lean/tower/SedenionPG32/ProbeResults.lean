import SedenionPG32.CDSignProbe

namespace SedenionPG32.CD.Ratio
open V

variable {l : Level} {P : V l → Prop} [DecidablePred P]

theorem local_test (P : V l → Prop) [DecidablePred P] (f : V l → Bool) :
    Real.TwoSided P ↔ Silent P f :=
  (Real.two_sided P).trans (starTest P f)

theorem sign_pair (h : ¬Real.TwoSided P) :
    ∃ i d t, P i ∧ ∀ f, Balanced P d t f → ¬Balanced P d t (toggle i f) :=
  by exact detectSign (fun c => h ((Real.two_sided P).mpr c))

end SedenionPG32.CD.Ratio
