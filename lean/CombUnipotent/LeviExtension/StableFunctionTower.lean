import CombUnipotent.LeviExtension.StableFunctionModule

/-! # The target action is compatible with complex scalars -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S U : Type} [CommRing S] [Algebra ℂ S] [AddCommGroup U] [Module ℂ U]
    [Module S U] [IsScalarTower ℂ S U] {A : Subalgebra ℂ (G → ℂ)}
    (B : Subalgebra ℂ (G → S)) (F : Submodule A (G → U))
    (h : ∀ b : B, ∀ x ∈ F, b.val • x ∈ F)

/-- The target action is compatible with complex scalars. -/
theorem stable_function_tower : letI : Module B ↥F := stableFunctionModule B F h; IsScalarTower ℂ B ↥F := by
  letI : Module B ↥F := stableFunctionModule B F h
  refine ⟨?_⟩
  intro a b x
  apply Subtype.ext
  funext g
  change (a • b.val g) • x.val g = a • (b.val g • x.val g)
  exact smul_assoc a (b.val g) (x.val g)

end BMSZ.Theory.LeviExtension.Effective
