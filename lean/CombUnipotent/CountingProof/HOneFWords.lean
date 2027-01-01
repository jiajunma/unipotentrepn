import CombUnipotent.CountingProof.HeckeAction

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type v'} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')

/-- Word products transported by a Coxeter identification. -/
theorem transport_word (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (l : List B) :
    e (cs.wordProd l) = cs'.wordProd (l.map f) := by
  induction l with
  | nil => simp [cs.wordProd_nil, cs'.wordProd_nil]
  | cons i l ih =>
      simp only [cs.wordProd_cons, cs'.wordProd_cons, List.map_cons, map_mul, hs, ih]

end BMSZ.Counting.Hecke
