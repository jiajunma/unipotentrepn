import CombUnipotent.LeviExtension.StableFunctionModule
import CombUnipotent.LeviExtension.StableFunctionTower
import CombUnipotent.LeviExtension.StableGradingScalar
import CombUnipotent.LeviExtension.ActionExtensionModule
import CombUnipotent.LeviExtension.ActionExtensionApply
import CombUnipotent.LeviExtension.ActionExtensionSource
import CombUnipotent.LeviExtension.ActionExtensionScalar

/-! # The section relation lifts to pure tensors -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S U : Type} [CommRing S] [Algebra ℂ S] [AddCommGroup U] [Module ℂ U]
    [Module S U] [IsScalarTower ℂ S U] {A : Subalgebra ℂ (G → ℂ)}
    (B : Subalgebra ℂ (G → S)) (F : Submodule A (G → U))
    (h : ∀ b : B, ∀ x ∈ F, b.val • x ∈ F)
variable {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- The section relation lifts to pure tensors. -/
theorem stable_grading_operator (b : B) (a : ℂ) (r : A)
    (hr : ∀ (g : G) (n : U), b.val g • n - a • n = r.val g • n)
    (z : Ω) (x : ↥F) :
    letI : Module B ↥F := stableFunctionModule B F h
    letI : IsScalarTower ℂ B ↥F := stable_function_tower B F h
    letI : Module B (Ω ⊗[ℂ] ↥F) := actionExtensionModule Ω B ↥F
    b • (z ⊗ₜ[ℂ] x) - algebraMap ℂ Ω a • (z ⊗ₜ[ℂ] x) = z ⊗ₜ[ℂ] (r • x) := by
  letI : Module B ↥F := stableFunctionModule B F h
  letI : IsScalarTower ℂ B ↥F := stable_function_tower B F h
  letI : Module B (Ω ⊗[ℂ] ↥F) := actionExtensionModule Ω B ↥F
  change b • (z ⊗ₜ[ℂ] x) - algebraMap ℂ Ω a • (z ⊗ₜ[ℂ] x) =
    z ⊗ₜ[ℂ] (r • x)
  rw [← action_extension_scalar Ω B ↥F a (z ⊗ₜ[ℂ] x)]
  rw [action_extension_source Ω B ↥F b (z ⊗ₜ[ℂ] x),
    action_extension_source Ω B ↥F (algebraMap ℂ B a) (z ⊗ₜ[ℂ] x)]
  rw [action_extension_apply Ω B ↥F b z x,
    action_extension_apply Ω B ↥F (algebraMap ℂ B a) z x]
  rw [← stable_grading_scalar B F h b a r hr x]
  exact (TensorProduct.tmul_sub (R := ℂ) z (b • x)
    (algebraMap ℂ B a • x)).symm

end BMSZ.Theory.LeviExtension.Effective
