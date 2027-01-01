import CombUnipotent.KazhdanLusztig.CanonicalKL
import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneKNormalized

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance Polynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type v'} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')

/-- The normalized R and P families are independent of the labelled system. -/
theorem transport_families (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) :
    pullFamilies e (klFamilies cs') = klFamilies cs := by
  exact (normalizedKL_existsUnique cs).unique
    (pull_normalized cs cs' e f hs (klFamilies cs') (klFamilies_spec cs'))
    (klFamilies_spec cs)

end BMSZ.Counting.Hecke
