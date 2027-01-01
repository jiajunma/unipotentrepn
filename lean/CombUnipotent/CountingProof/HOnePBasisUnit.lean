import CombUnipotent.CountingProof.HeckeProduct
import CombUnipotent.CountingProof.HOnePColumn

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- A basis multiplier evaluates to its index at the identity. -/
theorem standard_product_one (w : W) :
    product cs (standard w) (standard 1) = standard w := by
  rw [product_standard]
  exact OAI.KLInvariance.Hecke.standardUnit_basis_one cs parameter w

end BMSZ.Counting.Hecke
