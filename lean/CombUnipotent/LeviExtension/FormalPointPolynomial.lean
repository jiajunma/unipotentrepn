import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.LeviExtension.MatrixChartBase
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.Orbit.Eigenflag.LinearModel

/-! # Each linear-model component is the matrix-chart polynomial of its projected coordinate functional -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {X S R ι : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R]
    [Fintype ι] [DecidableEq ι] (b : X ≃ₗ[ℂ] (ι → ℂ)) (t : S ⊗[ℂ] X)
variable {Y α : Type} [AddCommGroup Y] [Module ℂ Y]
    (w : Y ≃ₗ[ℂ] (α → ℂ)) (p : X →ₗ[ℂ] Y)
    (W : α → MvPolynomial ι ℂ) (q : MvPolynomial ι ℂ →ₐ[ℂ] S)

/-- Each linear-model component is the matrix-chart polynomial of its projected coordinate functional. -/
theorem formal_point_polynomial (hW : linear_model b w p W) (i : α) :
    W i = matrixChartPolynomial b (((LinearMap.proj i).comp w.toLinearMap).comp p) := by
  apply polynomial_ext b
  intro x
  rw [matrix_chart_entry_eval b (((LinearMap.proj i).comp w.toLinearMap).comp p) x]
  simpa using hW i x

end BMSZ.Theory.LeviExtension.Effective
