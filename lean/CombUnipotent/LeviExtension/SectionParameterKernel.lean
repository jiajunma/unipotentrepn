import CombUnipotent.LeviExtension.SectionFibreRelations
import CombUnipotent.LeviExtension.ActionExtensionSource
import CombUnipotent.LeviExtension.SectionParameterDifference

/-! # Kernel equality reduces the second claim to generator membership -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S U X Ω : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup U] [Module ℂ U] [Module S U] [IsScalarTower ℂ S U]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}

/-- Kernel equality reduces the second claim to generator membership. -/
theorem section_parameter_kernel
    (u : G → S ⊗[ℂ] X) (c d : S) (F : Submodule A (G → U))
    (h : ∀ b : target u c d, ∀ x ∈ F, b.val • x ∈ F)
    (u₀ : Ω ⊗[ℂ] X) (c₀ : Ω) (Z : Type) [AddCommGroup Z] [Module Ω Z]
    (v : (Ω ⊗[ℂ] ↥F) →ₗ[Ω] Z) :
    letI : Module (target u c d) ↥F := stableFunctionModule _ F h
    letI : IsScalarTower ℂ (target u c d) ↥F := stable_function_tower _ F h
    ∀ (hker : v.ker = LinearMap.range (actionExtension Ω (target u c d) ↥F (totalCoefficient u c d none) - c₀ • (LinearMap.id : (Ω ⊗[ℂ] ↥F) →ₗ[Ω] (Ω ⊗[ℂ] ↥F)))),
      v.ker ≤ sectionFibreRelations u c d F h u₀ c₀ := by
  letI : Module (target u c d) ↥F := stableFunctionModule _ F h
  letI : IsScalarTower ℂ (target u c d) ↥F := stable_function_tower _ F h
  intro hker
  intro x hx
  rw [hker] at hx
  obtain ⟨y, hy⟩ := hx
  have hdiff :
      actionExtension Ω (target u c d) ↥F (totalCoefficient u c d none) y - c₀ • y = x := by
    simpa only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] using hy
  have hmem := section_parameter_difference u c d F h u₀ c₀ y
  rw [← hdiff]
  exact hmem

end BMSZ.Theory.LeviExtension.Effective
