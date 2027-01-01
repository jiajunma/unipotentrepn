import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneFVector
import CombUnipotent.CountingProof.HOneCStandard
import CombUnipotent.CountingProof.HOneCScale
import CombUnipotent.CountingProof.HOneCZero
import CombUnipotent.CountingProof.HOneCAdd

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type v'} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')

/-- Transport commutes with inversion of coefficients. -/
theorem transport_invertCoeffs (e : W ≃* W') (v : Regular W) : transport e (invertCoeffs v) = invertCoeffs (transport e v) := by
  induction v using Finsupp.induction_linear with
  | zero =>
      simp [invertCoeffs_zero]
  | add u v hu hv =>
      simp only [invertCoeffs_add, map_add, hu, hv]
  | single w c =>
      have hsingle : Finsupp.single w c = c • (standard w : Regular W) := by
        simp [standard, OAI.KLInvariance.Hecke.basis, Finsupp.smul_single]
      rw [hsingle]
      simp only [invertCoeffs_smul, map_smul, invertCoeffs_standard, transport_standard]

end BMSZ.Counting.Hecke
