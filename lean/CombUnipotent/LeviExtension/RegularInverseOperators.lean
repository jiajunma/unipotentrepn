import CombUnipotent.LeviExtension.RegularOperatorInverse

/-! # Inverse families of regular operators give an equivalence after specialization -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Inverse families of regular operators give an equivalence after specialization. -/
theorem regular_inverse_operators
    (χ : A →ₐ[ℂ] Ω) (T S : G → End ℂ U)
    (hT : ∀ u, (fun g ↦ T g u) ∈ regular A U)
    (hS : ∀ u, (fun g ↦ S g u) ∈ regular A U)
    (hTS : ∀ g u, T g (S g u) = u) (hST : ∀ g u, S g (T g u) = u) :
    ∃ w : (Ω ⊗[ℂ] U) ≃ₗ[Ω] (Ω ⊗[ℂ] U),
      w.toLinearMap = regularOperator (regularPointMap χ U) T ∧
      w.symm.toLinearMap = regularOperator (regularPointMap χ U) S := by
  have h₁ := regular_operator_inverse χ T S hT hS hTS
  have h₂ := regular_operator_inverse χ S T hS hT hST
  exact ⟨LinearEquiv.ofLinearMap _ _ h₁ h₂, rfl, rfl⟩

end BMSZ.Theory.LeviExtension.CompactBase
