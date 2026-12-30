import CombUnipotent.LeviExtension.RegularPointTensor
import CombUnipotent.LeviExtension.TensorRegularLift
import CombUnipotent.LeviExtension.TensorFunctionsPost
import CombUnipotent.LeviExtension.TensorCharacterPost

/-! # Postcomposition with a complex linear map extends by scalars at the character -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Postcomposition with a complex linear map extends by scalars at the character. -/
theorem regular_point_post (χ : A →ₐ[ℂ] Ω) (L : U →ₗ[ℂ] W)
    {y : G → U} (hy : y ∈ regular A U) :
    regularPointMap χ W (fun g ↦ L (y g)) = L.baseChange Ω (regularPointMap χ U y) := by
  obtain ⟨t, rfl⟩ := tensor_regular_lift hy
  rw [← tensor_functions_post L t, regular_point_tensor χ (L.lTensor A t),
    regular_point_tensor χ t, tensor_character_post]

end BMSZ.Theory.LeviExtension.CompactBase
