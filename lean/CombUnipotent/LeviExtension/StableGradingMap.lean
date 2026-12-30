import CombUnipotent.LeviExtension.StableFunctionModule
import CombUnipotent.LeviExtension.StableFunctionTower
import CombUnipotent.LeviExtension.ActionExtensionModule
import CombUnipotent.LeviExtension.StableGradingOperator

/-! # The pure-tensor identity extends to every tensor vector -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S U : Type} [CommRing S] [Algebra ℂ S] [AddCommGroup U] [Module ℂ U]
    [Module S U] [IsScalarTower ℂ S U] {A : Subalgebra ℂ (G → ℂ)}
    (B : Subalgebra ℂ (G → S)) (F : Submodule A (G → U))
    (h : ∀ b : B, ∀ x ∈ F, b.val • x ∈ F)
variable {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- The pure-tensor identity extends to every tensor vector. -/
theorem stable_grading_map (b : B) (a : ℂ) (r : A)
    (hr : ∀ (g : G) (n : U), b.val g • n - a • n = r.val g • n) :
    letI : Module B ↥F := stableFunctionModule B F h
    letI : IsScalarTower ℂ B ↥F := stable_function_tower B F h
    letI : Module B (Ω ⊗[ℂ] ↥F) := actionExtensionModule Ω B ↥F
    ∀ y : Ω ⊗[ℂ] ↥F, b • y - algebraMap ℂ Ω a • y = ((Algebra.lsmul ℂ ℂ ↥F r).baseChange Ω) y := by
  letI : Module B ↥F := stableFunctionModule B F h
  letI : IsScalarTower ℂ B ↥F := stable_function_tower B F h
  letI : Module B (Ω ⊗[ℂ] ↥F) := actionExtensionModule Ω B ↥F
  intro y
  induction y using TensorProduct.inductionOn with
  | tmul z x =>
      rw [LinearMap.baseChange_tmul]
      exact stable_grading_operator (Ω := Ω) B F h b a r hr z x
  | add y₁ y₂ ih₁ ih₂ =>
      simp only [smul_add, map_add]
      rw [← ih₁, ← ih₂]
      abel

end BMSZ.Theory.LeviExtension.Effective
