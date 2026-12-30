import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartPolynomial

/-! # The ambient tensor obtained by evaluating the finite chart coordinates -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- The ambient tensor obtained by evaluating the finite chart coordinates. -/
def chartTensorPoint (θ : MvPolynomial ι ℂ →+* Ω) : Ω ⊗[ℂ] X :=
  ∑ i, θ (MvPolynomial.X i) ⊗ₜ[ℂ] ((b.symm (Pi.basisFun ℂ ι i)).1 : X)

end BMSZ.Theory.LeviExtension.Effective
