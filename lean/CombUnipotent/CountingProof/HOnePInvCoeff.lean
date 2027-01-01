import CombUnipotent.CountingProof.HeckeProduct
import CombUnipotent.CountingProof.HOneRBasis

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Inversion pulls coefficients back by inversion. -/
theorem invertIndex_coeff (f : Regular W) (x : W) : invertIndex W f x = f x⁻¹ := by
  simp [invertIndex, Finsupp.domLCongr_apply]

end BMSZ.Counting.Hecke
