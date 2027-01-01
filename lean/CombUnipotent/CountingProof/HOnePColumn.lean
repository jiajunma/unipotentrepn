import CombUnipotent.CountingProof.HeckeProduct

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Left multiplication by a basis vector is the normalized word operator. -/
theorem product_standard (w : W) : product cs (standard w) = (OAI.KLInvariance.Hecke.standardUnit cs parameter w).val := by
  unfold product standard OAI.KLInvariance.Hecke.basis
  rw [Finsupp.linearCombination_single, one_smul]

end BMSZ.Counting.Hecke
