import CombUnipotent.LeviExtension.SectionConstantParameter
import CombUnipotent.LeviExtension.TotalValue
import CombUnipotent.LeviExtension.StableFunctionTower
import CombUnipotent.LeviExtension.ActionExtensionModule

/-! # The unit coefficient and unit value act trivially -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S U X Ω : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup U] [Module ℂ U] [Module S U] [IsScalarTower ℂ S U]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}

/-- The unit coefficient and unit value act trivially. -/
theorem section_unit_parameter (u : G → S ⊗[ℂ] X) (d : S)
    (F : Submodule A (G → U))
    (h : ∀ b : target u 1 d, ∀ x ∈ F, b.val • x ∈ F)
    (u₀ : Ω ⊗[ℂ] X) :
    letI : Module (target u 1 d) ↥F := stableFunctionModule (target u 1 d) F h
    letI : IsScalarTower ℂ (target u 1 d) ↥F := stable_function_tower (target u 1 d) F h
    letI : Module (target u 1 d) (Ω ⊗[ℂ] ↥F) := actionExtensionModule Ω (target u 1 d) ↥F
    ∀ x : Ω ⊗[ℂ] ↥F, totalCoefficient u 1 d none • x - totalValue u₀ 1 none • x = 0 := by
  letI : Module (target u 1 d) ↥F := stableFunctionModule (target u 1 d) F h
  letI : IsScalarTower ℂ (target u 1 d) ↥F :=
    stable_function_tower (target u 1 d) F h
  letI : Module (target u 1 d) (Ω ⊗[ℂ] ↥F) :=
    actionExtensionModule Ω (target u 1 d) ↥F
  show ∀ x : Ω ⊗[ℂ] ↥F,
    totalCoefficient u 1 d none • x - totalValue u₀ 1 none • x = 0
  intro x
  rw [section_constant_parameter u d]
  have hv : totalValue u₀ 1 none = (1 : Ω) := rfl
  rw [hv, one_smul, one_smul]
  exact sub_self x

end BMSZ.Theory.LeviExtension.Effective
