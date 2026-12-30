import CombUnipotent.LeviExtension.StableFunctionCarrier

/-! # Multiplication by the target algebra on the original space of functions -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S U : Type} [CommRing S] [Algebra ℂ S] [AddCommGroup U] [Module ℂ U]
    [Module S U] [IsScalarTower ℂ S U] {A : Subalgebra ℂ (G → ℂ)}
    (B : Subalgebra ℂ (G → S)) (F : Submodule A (G → U))
    (h : ∀ b : B, ∀ x ∈ F, b.val • x ∈ F)

/-- Multiplication by the target algebra on the original space of functions. -/
def stableFunctionModule : Module B ↥F :=
  (stableFunctionCarrier B F h).module

end BMSZ.Theory.LeviExtension.Effective
