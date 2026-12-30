import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import CombUnipotent.LeviExtension.LaurentSectionValue

/-! # Pass from the complex coefficient decomposition to the geometric field -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {F M : Type} [AddCommGroup F] [Module ℂ F] [AddCommGroup M] [Module ℂ M]
    (Ω : Type) [Field Ω] [Algebra ℂ Ω]

/-- Pass from the complex coefficient decomposition to the geometric field. -/
def laurentSectionExtension (e : M ≃ₗ[ℂ] (ℤ →₀ F)) :
    (Ω ⊗[ℂ] M) ≃ₗ[Ω] (ℤ →₀ (Ω ⊗[ℂ] F)) :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl Ω Ω) e).trans
    (TensorProduct.finsuppRight ℂ Ω Ω F ℤ)

end BMSZ.Theory.LeviExtension.Effective
