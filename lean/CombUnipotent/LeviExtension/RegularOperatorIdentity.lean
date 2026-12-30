import CombUnipotent.LeviExtension.RegularPointApply
import CombUnipotent.LeviExtension.RegularOperatorApply

/-! # Specialization of the identity family gives the identity over the extended field -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Specialization of the identity family gives the identity over the extended field. -/
theorem regular_operator_identity (χ : A →ₐ[ℂ] Ω) :
    regularOperator (regularPointMap χ U) (fun _ ↦ LinearMap.id : G → End ℂ U) =
      LinearMap.id := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a u
  rw [regular_operator_apply]
  simp only [LinearMap.id_apply]
  rw [regular_point_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end BMSZ.Theory.LeviExtension.CompactBase
