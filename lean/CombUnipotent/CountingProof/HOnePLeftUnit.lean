import CombUnipotent.CountingProof.HeckeProduct
import CombUnipotent.CountingProof.HOnePIdentity

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The identity basis element is a left unit. -/
theorem one_product (f : Regular W) : product cs (standard 1) f = f := by
  calc
    product cs (standard 1) f = (1 : Module.End Scalars (Regular W)) f := by
      rw [product_one_operator cs]
    _ = f := one_apply_eq_self f

end BMSZ.Counting.Hecke
