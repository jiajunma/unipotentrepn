import CombUnipotent.CountingProof.HeckeProduct
import CombUnipotent.CountingProof.HOnePOperator

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Associativity on the normalized regular representation. -/
theorem product_assoc (f g h : Regular W) :
    product cs (product cs f g) h = product cs f (product cs g h) := by
  rw [product_operator cs f g] <;> rfl

end BMSZ.Counting.Hecke
