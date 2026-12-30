import CombUnipotent.LeviExtension.TotalCoefficient

/-! # The polynomial of a linear functional in a finite linear chart -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {E ι : Type} [AddCommGroup E] [Module ℂ E]
    [Fintype ι] [DecidableEq ι] (b : E ≃ₗ[ℂ] (ι → ℂ))

/-- The polynomial of a linear functional in a finite linear chart. -/
def matrixChartPolynomial (l : Dual ℂ E) : MvPolynomial ι ℂ :=
  ∑ i, MvPolynomial.C (l (b.symm (Pi.basisFun ℂ ι i))) * MvPolynomial.X i

end BMSZ.Theory.LeviExtension.Effective
