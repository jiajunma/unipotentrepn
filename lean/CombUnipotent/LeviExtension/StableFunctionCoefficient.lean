import CombUnipotent.LeviExtension.StableFunctionModule

/-! # The new action is the original pointwise multiplication -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S U : Type} [CommRing S] [Algebra ℂ S] [AddCommGroup U] [Module ℂ U]
    [Module S U] [IsScalarTower ℂ S U] {A : Subalgebra ℂ (G → ℂ)}
    (B : Subalgebra ℂ (G → S)) (F : Submodule A (G → U))
    (h : ∀ b : B, ∀ x ∈ F, b.val • x ∈ F)

/-- The new action is the original pointwise multiplication. -/
theorem stable_function_coefficient (b : B) (x : F) :
    letI : Module B ↥F := stableFunctionModule B F h; (b • x).val = b.val • x.val := by
  rfl

end BMSZ.Theory.LeviExtension.Effective
