import CombUnipotent.LeviExtension.ActionExtensionModule

/-! # The restricted module recovers the coefficient operator on every tensor -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω B M : Type) [Field Ω] [Algebra ℂ Ω] [CommRing B] [Algebra ℂ B]
    [AddCommGroup M] [Module ℂ M] [Module B M] [IsScalarTower ℂ B M]

/-- The restricted module recovers the coefficient operator on every tensor. -/
theorem action_extension_source (Ω B M : Type) [Field Ω] [Algebra ℂ Ω] [CommRing B] [Algebra ℂ B]
    [AddCommGroup M] [Module ℂ M] [Module B M] [IsScalarTower ℂ B M]
    (b : B) (x : Ω ⊗[ℂ] M) :
    letI : Module B (Ω ⊗[ℂ] M) := actionExtensionModule Ω B M
    b • x = actionExtension Ω B M b x := by
  rfl

end BMSZ.Theory.LeviExtension.Effective
