import CombUnipotent.LeviExtension.RegularPointTensor

/-! # Evaluation of a scalar function times a constant vector is the corresponding pure tensor -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Evaluation of a scalar function times a constant vector is the corresponding pure tensor. -/
theorem regular_point_pure (χ : A →ₐ[ℂ] Ω) (a : A) (u : U) :
    regularPointMap χ U (fun g ↦ a.val g • u) = χ a ⊗ₜ[ℂ] u := by
  exact regular_point_tensor χ (a ⊗ₜ[ℂ] u)

end BMSZ.Theory.LeviExtension.CompactBase
