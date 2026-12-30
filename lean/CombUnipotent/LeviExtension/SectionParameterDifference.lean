import CombUnipotent.LeviExtension.SectionFibreRelations
import CombUnipotent.LeviExtension.ActionExtensionSource
import CombUnipotent.LeviExtension.TotalFibreRelations
import CombUnipotent.LeviExtension.StableFunctionTower

/-! # The none-case generator lies in sectionFibreRelations -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S U X Ω : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup U] [Module ℂ U] [Module S U] [IsScalarTower ℂ S U]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}

/-- The none-case generator lies in sectionFibreRelations. -/
theorem section_parameter_difference
    (u : G → S ⊗[ℂ] X) (c d : S)
    (F : Submodule A (G → U))
    (h : ∀ b : target u c d, ∀ x ∈ F, b.val • x ∈ F)
    (u₀ : Ω ⊗[ℂ] X) (c₀ : Ω) (x : Ω ⊗[ℂ] ↥F) :
    letI : Module (target u c d) ↥F := stableFunctionModule _ F h
    letI : IsScalarTower ℂ (target u c d) ↥F := stable_function_tower _ F h
    actionExtension Ω (target u c d) ↥F (totalCoefficient u c d none) x - c₀ • x ∈
      sectionFibreRelations u c d F h u₀ c₀ := by
  letI : Module (target u c d) ↥F := stableFunctionModule _ F h
  letI : IsScalarTower ℂ (target u c d) ↥F := stable_function_tower _ F h
  letI : Module (target u c d) (Ω ⊗[ℂ] ↥F) :=
    actionExtensionModule Ω (target u c d) ↥F
  change
    actionExtension Ω (target u c d) ↥F (totalCoefficient u c d none) x - c₀ • x ∈
      Submodule.span Ω
        (Set.range (fun v : Option (Dual ℂ X) × (Ω ⊗[ℂ] ↥F) =>
          totalCoefficient u c d v.1 • v.2 - totalValue u₀ c₀ v.1 • v.2))
  apply Submodule.subset_span
  refine ⟨(none, x), ?_⟩
  have hsrc :
      (totalCoefficient u c d none) • x =
        actionExtension Ω (target u c d) ↥F
          (totalCoefficient u c d none) x := by
    exact action_extension_source Ω (target u c d) ↥F
      (totalCoefficient u c d none) x
  simp only [totalValue, hsrc]

end BMSZ.Theory.LeviExtension.Effective
