import CombUnipotent.LeviExtension.StableFunctionModule

/-! # The constant unit acts as the identity on functions -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S U : Type} [CommRing S] [Algebra ℂ S] [AddCommGroup U] [Module ℂ U]
    [Module S U] [IsScalarTower ℂ S U] {A : Subalgebra ℂ (G → ℂ)}
    (F : Submodule A (G → U))

/-- The constant unit acts as the identity on functions. -/
theorem stable_unit_parameter (x : G → U) : (Function.const G (1 : S)) • x = x := by
  funext g
  exact one_smul S (x g)

end BMSZ.Theory.LeviExtension.Effective
