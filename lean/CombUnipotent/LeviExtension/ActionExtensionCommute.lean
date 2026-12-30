import CombUnipotent.LeviExtension.ActionExtensionModule

/-! # The extended coefficient action commutes with the value field -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω B M : Type) [Field Ω] [Algebra ℂ Ω] [CommRing B] [Algebra ℂ B]
    [AddCommGroup M] [Module ℂ M] [Module B M] [IsScalarTower ℂ B M]

/-- The extended coefficient action commutes with the value field. -/
theorem action_extension_commute (Ω B M : Type) [Field Ω] [Algebra ℂ Ω] [CommRing B] [Algebra ℂ B]
    [AddCommGroup M] [Module ℂ M] [Module B M] [IsScalarTower ℂ B M] :
    letI := actionExtensionModule Ω B M
    SMulCommClass B Ω (Ω ⊗[ℂ] M) := by
  letI := actionExtensionModule Ω B M
  exact ⟨fun b z x => map_smul (actionExtension Ω B M b) z x⟩

end BMSZ.Theory.LeviExtension.Effective
