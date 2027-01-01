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

/-- The inverse isomorphism respects the inverse labelling. -/
theorem inverse_simple (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) :
    ∀ j : B', e.symm (cs'.simple j) = cs.simple (f.symm j) := by
  intro j
  apply e.injective
  rw [e.apply_symm_apply, hs (f.symm j), f.apply_symm_apply]

end BMSZ.Counting.Hecke
