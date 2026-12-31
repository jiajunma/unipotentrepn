import CombUnipotent.LeviExtension.RegularOperator
import CombUnipotent.LeviExtension.RegularPointMap

/-! # The tensor identity follows from scalar balancing and additivity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {U W B : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [CommRing B] [Algebra ℂ B] (j : W →ₗ[ℂ] U) (a : U) (D : B ⊗[ℂ] W) (t : B)
    {Ω : Type} [Field Ω] [Algebra ℂ Ω] (w : B →ₐ[ℂ] Ω)

/-- The tensor identity follows from scalar balancing and additivity. -/
theorem pencil_evaluation_base {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W] (j : W →ₗ[ℂ] U) (a : U) (v : W) (z : ℂ) : z • ((1 : ℂ) ⊗ₜ[ℂ] a) + j.lTensor ℂ ((1 : ℂ) ⊗ₜ[ℂ] v) = (1 : ℂ) ⊗ₜ[ℂ] (z • a + j v) := by
  rw [LinearMap.lTensor_tmul, TensorProduct.tmul_add, TensorProduct.tmul_smul]

end BMSZ.Theory.LeviExtension.CompactBase
