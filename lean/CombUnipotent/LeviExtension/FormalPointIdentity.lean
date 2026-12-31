import CombUnipotent.LeviExtension.FormalPointVariables
import CombUnipotent.LeviExtension.MatrixChartValue
import CombUnipotent.LeviExtension.MatrixChartBase
import CombUnipotent.LeviExtension.MatrixDualReadAdd
import CombUnipotent.LeviExtension.MatrixDualReadScalar

/-! # Agreement on matrix chart polynomials implies equality of algebra homomorphisms -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X S R ι : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R]
    [Fintype ι] [DecidableEq ι] (b : X ≃ₗ[ℂ] (ι → ℂ)) (t : S ⊗[ℂ] X)

/-- Agreement on matrix chart polynomials implies equality of algebra homomorphisms. -/
theorem formal_point_identity {X S ι : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] [CommRing S] [Algebra ℂ S] [Fintype ι] [DecidableEq ι] (b : X ≃ₗ[ℂ] (ι → ℂ)) (t : S ⊗[ℂ] X) (q : MvPolynomial ι ℂ →ₐ[ℂ] S) (hq : ∀ l : Dual ℂ X, q (matrixChartPolynomial b l) = read l t) (p : MvPolynomial ι ℂ →ₐ[ℂ] S) (hp : ∀ l : Dual ℂ X, p (matrixChartPolynomial b l) = read l t) : p = q := by
  apply MvPolynomial.algHom_ext
  intro i
  calc
    p (MvPolynomial.X i) =
        p (matrixChartPolynomial b ((LinearMap.proj i).comp b.toLinearMap)) := by
      rw [matrix_chart_base b i]
    _ = read ((LinearMap.proj i).comp b.toLinearMap) t := hp _
    _ = q (matrixChartPolynomial b ((LinearMap.proj i).comp b.toLinearMap)) := (hq _).symm
    _ = q (MvPolynomial.X i) := by
      rw [matrix_chart_base b i]

end BMSZ.Theory.LeviExtension.Effective
