import CombUnipotent.LeviExtension.ActionExtensionModule

/-! # The extended coefficient action on pure tensors -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω B M : Type) [Field Ω] [Algebra ℂ Ω] [CommRing B] [Algebra ℂ B]
    [AddCommGroup M] [Module ℂ M] [Module B M] [IsScalarTower ℂ B M]

/-- The extended coefficient action on pure tensors. -/
theorem action_extension_apply (b : B) (z : Ω) (m : M) :
    (actionExtension Ω B M b) (z ⊗ₜ[ℂ] m) = z ⊗ₜ[ℂ] (b • m) := by
  change ((Algebra.lsmul ℂ ℂ M b).baseChange Ω) (z ⊗ₜ[ℂ] m) = z ⊗ₜ[ℂ] (b • m)
  rw [LinearMap.baseChange_tmul]
  rfl

end BMSZ.Theory.LeviExtension.Effective
