import CombUnipotent.LeviExtension.ActionExtensionTower

/-! # Extending multiplication by a complex scalar gives its field value -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω B M : Type) [Field Ω] [Algebra ℂ Ω] [CommRing B] [Algebra ℂ B]
    [AddCommGroup M] [Module ℂ M] [Module B M] [IsScalarTower ℂ B M]

/-- Extending multiplication by a complex scalar gives its field value. -/
theorem action_extension_scalar (a : ℂ) (x : Ω ⊗[ℂ] M) :
    letI := actionExtensionModule Ω B M
    algebraMap ℂ B a • x = algebraMap ℂ Ω a • x := by
  letI : Module B (Ω ⊗[ℂ] M) := actionExtensionModule Ω B M
  haveI : IsScalarTower ℂ B (Ω ⊗[ℂ] M) := action_extension_tower Ω B M
  change algebraMap ℂ B a • x = algebraMap ℂ Ω a • x
  simp only [IsScalarTower.algebraMap_smul]

end BMSZ.Theory.LeviExtension.Effective
