import CombUnipotent.LeviExtension.ActionExtensionModule

/-! # The coefficient action and the original complex scalars form a tower -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω B M : Type) [Field Ω] [Algebra ℂ Ω] [CommRing B] [Algebra ℂ B]
    [AddCommGroup M] [Module ℂ M] [Module B M] [IsScalarTower ℂ B M]

/-- The coefficient action and the original complex scalars form a tower. -/
theorem action_extension_tower (Ω B M : Type) [Field Ω] [Algebra ℂ Ω] [CommRing B] [Algebra ℂ B]
    [AddCommGroup M] [Module ℂ M] [Module B M] [IsScalarTower ℂ B M] :
    letI : Module B (Ω ⊗[ℂ] M) := actionExtensionModule Ω B M
    IsScalarTower ℂ B (Ω ⊗[ℂ] M) := by
  letI : Module B (Ω ⊗[ℂ] M) := actionExtensionModule Ω B M
  constructor
  intro a b x
  change (actionExtension Ω B M (a • b)) x =
    a • (actionExtension Ω B M b x)
  simp [map_smul]

end BMSZ.Theory.LeviExtension.Effective
