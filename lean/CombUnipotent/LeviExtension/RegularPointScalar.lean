import CombUnipotent.LeviExtension.RegularPointTensor
import CombUnipotent.LeviExtension.TensorRegularLift
import CombUnipotent.LeviExtension.TensorFunctionsScalar
import CombUnipotent.LeviExtension.TensorCharacterScalar

/-! # Specializing a regular function intertwines scalar multiplication with the character -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Specializing a regular function intertwines scalar multiplication with the character. -/
theorem regular_point_scalar (χ : A →ₐ[ℂ] Ω) (a : A) {y : G → U}
    (hy : y ∈ regular A U) :
    regularPointMap χ U (a • y) = χ a • regularPointMap χ U y := by
  obtain ⟨t, rfl⟩ := tensor_regular_lift hy
  rw [← tensor_functions_scalar]
  simp only [regular_point_tensor]
  exact tensor_character_scalar χ a t

end BMSZ.Theory.LeviExtension.CompactBase
