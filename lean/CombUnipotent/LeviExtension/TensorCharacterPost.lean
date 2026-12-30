import CombUnipotent.LeviExtension.TensorFunctions

/-! # Applying the point character to coefficients commutes with a change of vector values -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Applying the point character to coefficients commutes with a change of vector values. -/
theorem tensor_character_post (χ : A →ₐ[ℂ] Ω) (L : U →ₗ[ℂ] W) (t : A ⊗[ℂ] U) :
    χ.toLinearMap.rTensor W (L.lTensor A t) =
      (L.baseChange Ω) (χ.toLinearMap.rTensor U t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a u => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end BMSZ.Theory.LeviExtension.CompactBase
