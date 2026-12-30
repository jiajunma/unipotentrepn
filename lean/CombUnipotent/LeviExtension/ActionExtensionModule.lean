import CombUnipotent.LeviExtension.ActionExtension

/-! # The original coefficient algebra acting on the extended vector space -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω B M : Type) [Field Ω] [Algebra ℂ Ω] [CommRing B] [Algebra ℂ B]
    [AddCommGroup M] [Module ℂ M] [Module B M] [IsScalarTower ℂ B M]

/-- Use this module locally. The coefficient algebra acts on the second factor. -/
def actionExtensionModule : Module B (Ω ⊗[ℂ] M) :=
  Module.compHom (Ω ⊗[ℂ] M) (actionExtension Ω B M).toRingHom

end BMSZ.Theory.LeviExtension.Effective
