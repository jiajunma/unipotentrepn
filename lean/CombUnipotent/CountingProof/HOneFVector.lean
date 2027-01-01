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

/-- Reindex a standard basis vector. -/
theorem transport_standard (e : W ≃* W') (w : W) :
    transport e (standard w) = standard (e w) := by
  change Finsupp.domLCongr e.toEquiv (Finsupp.single w 1) =
    Finsupp.single (e w) 1
  exact Finsupp.domLCongr_single e.toEquiv w 1

end BMSZ.Counting.Hecke
