import CombUnipotent.LeviExtension.FormalPointRead
import CombUnipotent.LeviExtension.FormalPointVariables
import CombUnipotent.LeviExtension.MatrixChartValue
import CombUnipotent.LeviExtension.MatrixChartBase
import CombUnipotent.LeviExtension.MatrixDualReadAdd
import CombUnipotent.LeviExtension.MatrixDualReadScalar

/-! # Ground change sends the coordinate variables to zero -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X S R ι : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R]
    [Fintype ι] [DecidableEq ι] (b : X ≃ₗ[ℂ] (ι → ℂ)) (t : S ⊗[ℂ] X)

/-- Ground change sends the coordinate variables to zero. -/
theorem formal_point_origin (q : MvPolynomial ι ℂ →ₐ[ℂ] S) (hq : ∀ l : Dual ℂ X, q (matrixChartPolynomial b l) = read l t) (u : S →ₐ[ℂ] R) (ht : u.toLinearMap.rTensor X t = 0) : ∀ i, u (q (MvPolynomial.X i)) = 0 := by
  intro i
  rw [formal_point_variables b t q hq i,
    formal_point_read t u ((LinearMap.proj i).comp b.toLinearMap), ht, map_zero]

end BMSZ.Theory.LeviExtension.Effective
