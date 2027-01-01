import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVEqual
import CombUnipotent.CountingProof.HOneVSpec
import CombUnipotent.CountingProof.HOneTSpec

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type v'} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')

/-- The normalized integral canonical columns agree under the identification. -/
theorem transport_canonical (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (y : W) : transport e (canonical cs y) = canonical cs' (e y) := by
  exact (canonical_eq_of_column cs' (transport_isColumn cs cs' e f hs (canonical_spec cs y))).symm

end BMSZ.Counting.Hecke
