import CombUnipotent.LeviExtension.CenteredChartCompose
import CombUnipotent.LeviExtension.CenteredChartZero
import CombUnipotent.LeviExtension.CenteredChartShift
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # The two centered shifts are mutual inverses -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {E ι : Type} [AddCommGroup E] [Module ℂ E]
    [Fintype ι] [DecidableEq ι] (b : E ≃ₗ[ℂ] (ι → ℂ)) (u : E)

/-- The two centered shifts are mutual inverses. -/
theorem centered_chart_inverse {E ι : Type} [AddCommGroup E] [Module ℂ E] [Fintype ι] [DecidableEq ι] (b : E ≃ₗ[ℂ] (ι → ℂ)) (u : E) :
  Function.LeftInverse (centeredChartShift b (-u)) (centeredChartShift b u) ∧
    Function.RightInverse (centeredChartShift b (-u)) (centeredChartShift b u) := by
  constructor
  · intro p
    have hcomp :
        (centeredChartShift b (-u)).comp (centeredChartShift b u) =
          AlgHom.id ℂ (MvPolynomial ι ℂ) := by
      rw [centered_chart_compose (b := b) (u := -u), neg_add_cancel,
        centered_chart_zero]
    have hp := congrArg
      (fun f : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ => f p) hcomp
    simpa using hp
  · intro p
    have hcomp :
        (centeredChartShift b u).comp (centeredChartShift b (-u)) =
          AlgHom.id ℂ (MvPolynomial ι ℂ) := by
      rw [centered_chart_compose (b := b) (u := u), add_neg_cancel,
        centered_chart_zero]
    have hp := congrArg
      (fun f : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ => f p) hcomp
    simpa using hp

end BMSZ.Theory.LeviExtension.Effective
