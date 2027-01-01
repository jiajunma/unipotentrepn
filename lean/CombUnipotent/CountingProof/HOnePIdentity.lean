import CombUnipotent.CountingProof.HeckeProduct
import CombUnipotent.CountingProof.HOnePColumn

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The identity basis element acts as the identity operator. -/
theorem product_one_operator : product cs (standard 1) = 1 := by
  rw [product_standard, OAI.KLInvariance.Hecke.standardUnit_one] <;> rfl

end BMSZ.Counting.Hecke
