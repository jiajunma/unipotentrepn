import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # Translate a polynomial in a finite linear chart by the chart coordinates of its centre -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {E ι : Type} [AddCommGroup E] [Module ℂ E]
    [Fintype ι] [DecidableEq ι] (b : E ≃ₗ[ℂ] (ι → ℂ)) (u : E)

/-- Translate a polynomial in a finite linear chart by the chart coordinates of its centre. -/
def centeredChartShift : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
  MvPolynomial.aeval fun i ↦ MvPolynomial.X i + MvPolynomial.C (b u i)

end BMSZ.Theory.LeviExtension.Effective
