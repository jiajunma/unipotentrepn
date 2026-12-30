import CombUnipotent.LeviExtension.TotalFibreRelations
import CombUnipotent.LeviExtension.StableFunctionTower
import CombUnipotent.LeviExtension.ActionExtensionModule

/-! # The geometric fibre equations on the original regular sections -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S U X Ω : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup U] [Module ℂ U] [Module S U] [IsScalarTower ℂ S U]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}

/-- The geometric fibre equations on the original regular sections. -/
def sectionFibreRelations (u : G → S ⊗[ℂ] X) (c d : S)
    (F : Submodule A (G → U))
    (h : ∀ b : target u c d, ∀ x ∈ F, b.val • x ∈ F)
    (u₀ : Ω ⊗[ℂ] X) (c₀ : Ω) : Submodule Ω (Ω ⊗[ℂ] ↥F) :=
  letI : Module (target u c d) ↥F := stableFunctionModule _ F h
  letI : IsScalarTower ℂ (target u c d) ↥F := stable_function_tower _ F h
  letI : Module (target u c d) (Ω ⊗[ℂ] ↥F) := actionExtensionModule Ω _ ↥F
  totalFibreRelations u c d u₀ c₀ (Ω ⊗[ℂ] ↥F)

end BMSZ.Theory.LeviExtension.Effective
