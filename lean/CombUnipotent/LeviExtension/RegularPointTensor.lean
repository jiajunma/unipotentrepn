import CombUnipotent.LeviExtension.RegularPointMap

/-! # Evaluation on a regular tensor agrees with applying the character in the scalar variable -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Evaluation on a regular tensor agrees with applying the character in the scalar variable. -/
theorem regular_point_tensor (χ : A →ₐ[ℂ] Ω) (t : A ⊗[ℂ] U) :
    regularPointMap χ U (tensorFunctions A U t) = χ.toLinearMap.rTensor U t := by
  letI : AddCommGroup (A ⊗[ℂ] U) := TensorProduct.addCommGroup
  have hker : LinearMap.ker (tensorFunctions A U) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (tensor_functions_injective A U)
  have hleft : (tensorFunctions A U).leftInverse (tensorFunctions A U t) = t :=
    LinearMap.leftInverse_apply_of_inj hker t
  exact congrArg (χ.toLinearMap.rTensor U) hleft

end BMSZ.Theory.LeviExtension.CompactBase
