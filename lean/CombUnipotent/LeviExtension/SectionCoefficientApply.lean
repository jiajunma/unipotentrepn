import CombUnipotent.LeviExtension.StableFunctionModule
import CombUnipotent.LeviExtension.StableFunctionTower
import CombUnipotent.LeviExtension.TotalCoefficient
import CombUnipotent.LeviExtension.SectionCoefficientAction
import CombUnipotent.LeviExtension.SectionFibreRelations

/-! # The generator action is pointwise multiplication by its total coefficient -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S U X Ω : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup U] [Module ℂ U] [Module S U] [IsScalarTower ℂ S U]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}

/-- The generator action is pointwise multiplication by its total coefficient. -/
theorem section_coefficient_apply (u : G → S ⊗[ℂ] X) (c d : S)
    (F : Submodule A (G → U))
    (h : ∀ b : target u c d, ∀ x ∈ F, b.val • x ∈ F)
    (i : Option (Dual ℂ X)) (f : ↥F) :
    (sectionCoefficientAction u c d F h i f).val =
      (totalCoefficient u c d i).val • f.val := by
  letI : Module (target u c d) ↥F := stableFunctionModule _ F h
  letI : IsScalarTower ℂ (target u c d) ↥F := stable_function_tower _ F h
  change ((Algebra.lsmul ℂ ℂ ↥F (totalCoefficient u c d i)) f).val = _
  rfl

end BMSZ.Theory.LeviExtension.Effective
