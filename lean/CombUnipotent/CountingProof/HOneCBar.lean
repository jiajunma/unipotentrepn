import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneCStandard
import CombUnipotent.CountingProof.HOneCBarColumn
import CombUnipotent.CountingProof.HOneCZero
import CombUnipotent.CountingProof.HOneCAdd
import CombUnipotent.CountingProof.HOneCScale

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Inverting coefficients conjugates the linear inverse-column map. -/
theorem invertCoeffs_barLinear (v : Regular W) :
    invertCoeffs (OAI.KLInvariance.Hecke.barLinear cs parameter v) =
      OAI.KLInvariance.Hecke.barLinear cs (-parameter) (invertCoeffs v) := by
  induction v using Finsupp.induction_linear with
  | zero =>
      simp only [map_zero, invertCoeffs_zero]
  | add f g hf hg =>
      simp only [map_add, invertCoeffs_add, hf, hg]
  | single w c =>
      have hs : (Finsupp.single w c : Regular W) = c • standard w := by
        simp [standard, OAI.KLInvariance.Hecke.basis, Finsupp.smul_single]
      have hb1 : OAI.KLInvariance.Hecke.barLinear cs parameter (standard w) =
          OAI.KLInvariance.Hecke.barBasis cs parameter w :=
        OAI.KLInvariance.Hecke.barLinear_basis cs parameter w
      have hb2 : OAI.KLInvariance.Hecke.barLinear cs (-parameter) (standard w) =
          OAI.KLInvariance.Hecke.barBasis cs (-parameter) w :=
        OAI.KLInvariance.Hecke.barLinear_basis cs (-parameter) w
      simp only [hs, map_smul, invertCoeffs_smul, invertCoeffs_standard, hb1, hb2,
        invertCoeffs_barBasis]

end BMSZ.Counting.Hecke
