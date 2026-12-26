import SedenionPG32.SparseCode

namespace SedenionPG32.CD.Sparse
open V
variable {n : Level} {k : Nat} {X : Type}

theorem back {A B : V n → Prop} (h : Same A B) : Same B A :=
  fun i d => (h i d).symm

theorem noBlank {S : V n → Prop} (a : Active S) (h : Same S blank) : False := by
  obtain ⟨i,p,d⟩ := a
  exact (h i d).mp p

theorem oneActive (u : Direction k) : Active (one u) := ⟨_,rfl,u.property⟩

theorem bodyInj (f : X → V (stage k) → Prop) (a : ∀ x, Active (f x))
    (inj : ∀ x y, Same (f x) (f y) → x = y)
    (q r : Body k X) (l : Same (leftSet f q) (leftSet f r))
    (t : Same (rightSet f q) (rightSet f r)) : q = r := by
  rcases q with x|x|x <;> rcases r with y|y|y
  · exact congrArg Sum.inl (inj x y l)
  · exact False.elim (noBlank (a x) l)
  · exact False.elim (noBlank (oneActive y) (back t))
  · exact False.elim (noBlank (a y) (back l))
  · have e := inj x y t; subst y; rfl
  · exact False.elim (noBlank (oneActive y) (back l))
  · exact False.elim (noBlank (oneActive x) t)
  · exact False.elim (noBlank (oneActive x) l)
  · have e : x = y := Subtype.ext ((l x.val x.property).mp rfl)
    rw [e]

theorem bareNe (f : X → V (stage k) → Prop) (a : ∀ x, Active (f x))
    (q : Body k X) (g : Bool)
    (h : Same (place (leftSet f q) (rightSet f q) g) (place blank blank true)) : False := by
  obtain ⟨l,t,_⟩ := dissect h
  rcases bodyActive f a q with u|v
  · exact noBlank u l
  · exact noBlank v t

theorem sameBody (f : X → V (stage k) → Prop) (a : ∀ x, Active (f x))
    (inj : ∀ x y, Same (f x) (f y) → x = y) (q r : Body k X) (g t : Bool)
    (h : Same (place (leftSet f q) (rightSet f q) g)
      (place (leftSet f r) (rightSet f r) t)) : q = r ∧ g = t := by
  obtain ⟨l,u,e⟩ := dissect h
  exact ⟨bodyInj f a inj q r l u,e⟩

theorem layerInj (f : X → V (stage k) → Prop) (a : ∀ x, Active (f x))
    (inj : ∀ x y, Same (f x) (f y) → x = y) (u v : Layer k X)
    (h : Same (layer f u) (layer f v)) : u = v := by
  rcases u with u|q|q <;> rcases v with v|r|r
  · cases u; cases v; rfl
  · exact False.elim (bareNe f a r false (back h))
  · exact False.elim (bareNe f a r true (back h))
  · exact False.elim (bareNe f a q false h)
  · rw [(sameBody f a inj q r false false h).1]
  · cases (sameBody f a inj q r false true h).2
  · exact False.elim (bareNe f a q true h)
  · cases (sameBody f a inj q r true false h).2
  · rw [(sameBody f a inj q r true true h).1]

theorem uniqueCode (k : Nat) (a b : Code k) (h : Same (axes k a) (axes k b)) : a = b := by
  induction k with
  | zero => exact Subtype.ext (rawUnique a.val b.val h)
  | succ k ih => exact layerInj (axes k) (fun c => (codeSound k c).1) ih a b h

end SedenionPG32.CD.Sparse
