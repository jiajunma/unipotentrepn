import CombUnipotent.CountingProof.HeckeProduct
import CombUnipotent.CountingProof.HOnePPairBasis

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The standard basis is orthonormal for the bilinear form. -/
theorem pairing_delta (x y : W) : pairing W (standard x) (standard y) = if x = y then (1 : Scalars) else 0 := by
  rw [pairing_standard]
  classical
  by_cases h : x = y
  · subst y
    simp [standard, OAI.KLInvariance.Hecke.basis, Finsupp.single_apply]
  · simp [standard, OAI.KLInvariance.Hecke.basis, Finsupp.single_apply, h, Ne.symm h]

end BMSZ.Counting.Hecke
