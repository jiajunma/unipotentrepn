import CombUnipotent.LeviExtension.MatrixChartBase
import CombUnipotent.LeviExtension.MatrixChartValue
import CombUnipotent.LeviExtension.MatrixDualReadAdd
import CombUnipotent.LeviExtension.MatrixDualReadScalar

/-! # Evaluate q on coordinate polynomials using hq -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X S R ι : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R]
    [Fintype ι] [DecidableEq ι] (b : X ≃ₗ[ℂ] (ι → ℂ)) (t : S ⊗[ℂ] X)

/-- Evaluate q on coordinate polynomials using hq. -/
theorem formal_point_variables (q : MvPolynomial ι ℂ →ₐ[ℂ] S) (hq : ∀ l : Dual ℂ X, q (matrixChartPolynomial b l) = read l t) : ∀ i : ι, q (MvPolynomial.X i) = read ((LinearMap.proj i).comp b.toLinearMap) t := by
  intro i
  rw [← matrix_chart_base b i]
  exact hq ((LinearMap.proj i).comp b.toLinearMap)

end BMSZ.Theory.LeviExtension.Effective
