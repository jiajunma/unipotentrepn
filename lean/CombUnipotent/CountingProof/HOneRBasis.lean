import CombUnipotent.CountingProof.HeckeAction

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Inversion permutes the regular basis. -/
theorem invertIndex_standard (w : W) :
    invertIndex W (standard w) = standard (w⁻¹) := by
  simp [invertIndex, standard, OAI.KLInvariance.Hecke.basis,
    Finsupp.domLCongr_single]

end BMSZ.Counting.Hecke
