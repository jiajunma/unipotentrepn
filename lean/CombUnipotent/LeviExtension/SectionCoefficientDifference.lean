import CombUnipotent.LeviExtension.StableFunctionModule
import CombUnipotent.LeviExtension.StableFunctionTower
import CombUnipotent.LeviExtension.TotalCoefficient
import CombUnipotent.LeviExtension.SectionFibreRelations
import CombUnipotent.LeviExtension.SectionCoefficientAction

/-! # Each goal element is a spanning generator -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S U X Ω : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup U] [Module ℂ U] [Module S U] [IsScalarTower ℂ S U]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}

/-- Each goal element is a spanning generator. -/
theorem section_coefficient_difference
    (u : G → S ⊗[ℂ] X) (c d : S)
    (F : Submodule A (G → U))
    (h : ∀ b : target u c d, ∀ x ∈ F, b.val • x ∈ F)
    (i : Option (Dual ℂ X))
    (u₀ : Ω ⊗[ℂ] X) (c₀ : Ω)
    (x : Ω ⊗[ℂ] ↥F) :
    (sectionCoefficientAction u c d F h i).baseChange Ω x -
      totalValue u₀ c₀ i • x ∈
        sectionFibreRelations u c d F h u₀ c₀ := by
  letI : Module (target u c d) ↥F := stableFunctionModule _ F h
  letI : IsScalarTower ℂ (target u c d) ↥F := stable_function_tower _ F h
  letI : Module (target u c d) (Ω ⊗[ℂ] ↥F) := actionExtensionModule Ω _ ↥F
  have hbase : (sectionCoefficientAction u c d F h i).baseChange Ω x =
      totalCoefficient u c d i • x := by
    rfl
  rw [hbase]
  unfold sectionFibreRelations totalFibreRelations
  exact Submodule.subset_span ⟨(i, x), rfl⟩

end BMSZ.Theory.LeviExtension.Effective
