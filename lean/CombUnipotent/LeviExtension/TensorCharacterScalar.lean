import CombUnipotent.LeviExtension.TensorFunctions

/-! # Applying the point character on coefficients carries scalar multiplication to multiplication by its value -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Applying the point character on coefficients carries scalar multiplication to multiplication by its value. -/
theorem tensor_character_scalar (χ : A →ₐ[ℂ] Ω) (a : A) (t : A ⊗[ℂ] U) :
    χ.toLinearMap.rTensor U (a • t) =
      χ a • χ.toLinearMap.rTensor U t := by
  induction t with
  | tmul b u =>
      rw [TensorProduct.smul_tmul', LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
      change (χ (a * b)) ⊗ₜ[ℂ] u = (χ a * χ b) ⊗ₜ[ℂ] u
      rw [map_mul]
  | add x y hx hy =>
      simp only [smul_add, map_add, hx, hy]

end BMSZ.Theory.LeviExtension.CompactBase
