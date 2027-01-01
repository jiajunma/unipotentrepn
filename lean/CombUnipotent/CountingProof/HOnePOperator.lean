import CombUnipotent.CountingProof.HeckeProduct
import CombUnipotent.CountingProof.HOnePUnit
import CombUnipotent.CountingProof.HOnePExt
import CombUnipotent.CountingProof.HOnePCommute

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Multiplication represents the product by composition of operators. -/
theorem product_operator (f g : Regular W) :
    product cs (product cs f g) = product cs f * product cs g := by
  apply multiplier_ext cs
  · intro i
    exact product_commute_right cs (product cs f g) i
  · intro i
    exact Commute.mul_left (product_commute_right cs f i) (product_commute_right cs g i)
  · rw [product_one, mul_apply_eq_comp, product_one]

end BMSZ.Counting.Hecke
