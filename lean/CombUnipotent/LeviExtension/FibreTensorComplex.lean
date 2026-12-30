import CombUnipotent.LeviExtension.EntryTensorForward
import CombUnipotent.LeviExtension.EntryTensorEquivalence

/-! # Construct the map by complex base change and composition -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω A N : Type) [Field Ω] [Algebra ℂ Ω] [CommRing A] [Algebra ℂ A]
    [Algebra A Ω] [IsScalarTower ℂ A Ω]
    [AddCommGroup N] [Module ℂ N] [Module A N] [IsScalarTower ℂ A N]


/-- Construct the map by complex base change and composition. -/
theorem fibre_tensor_complex : ∃ f : N →ₗ[ℂ] (Ω ⊗[A] N), ∀ n : N, f n = (1 : Ω) ⊗ₜ[A] n := by
  let b : N →ₗ[ℂ] (Ω ⊗[A] N) :=
    (TensorProduct.mk A Ω N (1 : Ω)).restrictScalars ℂ
  refine ⟨((LinearMap.liftBaseChange Ω b).restrictScalars ℂ).comp
    (TensorProduct.mk ℂ Ω N (1 : Ω)), ?_⟩
  intro n
  change (LinearMap.liftBaseChange Ω b) ((1 : Ω) ⊗ₜ[ℂ] n) =
    (1 : Ω) ⊗ₜ[A] n
  rw [LinearMap.liftBaseChange_tmul]
  simp [b]

end BMSZ.Theory.LeviExtension.Effective
