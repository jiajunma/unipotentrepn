import CombUnipotent.LeviExtension.StableFunctionModule
import CombUnipotent.LeviExtension.StableFunctionTower
import CombUnipotent.LeviExtension.TotalCoefficient
import CombUnipotent.LeviExtension.ActionExtension
import CombUnipotent.LeviExtension.SectionCoefficientAction
import CombUnipotent.LeviExtension.SectionFibreRelations

/-! # Base change of the section coefficient action agrees with its extension -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S U X Ω : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup U] [Module ℂ U] [Module S U] [IsScalarTower ℂ S U]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}

/-- Base change of the section coefficient action agrees with its extension. -/
theorem section_coefficient_base_change (u : G → S ⊗[ℂ] X) (c d : S)
    (F : Submodule A (G → U))
    (h : ∀ b : target u c d, ∀ x ∈ F, b.val • x ∈ F)
    (i : Option (Dual ℂ X)) :
    letI : Module (target u c d) ↥F := stableFunctionModule _ F h
    letI : IsScalarTower ℂ (target u c d) ↥F := stable_function_tower _ F h
    (sectionCoefficientAction u c d F h i).baseChange Ω =
      actionExtension Ω (target u c d) ↥F (totalCoefficient u c d i) := by
  letI : Module (target u c d) ↥F := stableFunctionModule _ F h
  letI : IsScalarTower ℂ (target u c d) ↥F := stable_function_tower _ F h
  rfl

end BMSZ.Theory.LeviExtension.Effective
