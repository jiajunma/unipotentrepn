import CombUnipotent.LeviExtension.RegularOperator
import CombUnipotent.LeviExtension.RegularPointMap

/-! # Evaluate the scalar-extended map on the specified pure tensor -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {U W B : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [CommRing B] [Algebra ℂ B] (j : W →ₗ[ℂ] U) (a : U) (D : B ⊗[ℂ] W) (t : B)
    {Ω : Type} [Field Ω] [Algebra ℂ Ω] (w : B →ₐ[ℂ] Ω)

/-- Evaluate the scalar-extended map on the specified pure tensor. -/
theorem pencil_evaluation_vector {U : Type} {B : Type} [AddCommGroup U] [Module ℂ U] [CommRing B] [Algebra ℂ B] (a : U) (t : B) {Ω : Type} [Field Ω] [Algebra ℂ Ω] (w : B →ₐ[ℂ] Ω) : w.toLinearMap.rTensor U (t ⊗ₜ[ℂ] a) = w t • ((1 : Ω) ⊗ₜ[ℂ] a) := by
  rw [LinearMap.rTensor_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rfl

end BMSZ.Theory.LeviExtension.CompactBase
