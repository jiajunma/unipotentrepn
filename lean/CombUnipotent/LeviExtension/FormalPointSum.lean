import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.LeviExtension.MatrixChartBase
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.Orbit.Eigenflag.LinearModel

/-! # The induced map sends the sum to zero -/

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

/-- The induced map sends the sum to zero. -/
theorem formal_point_sum (x : X) (z : S) (h : p.lTensor S t = 0) (hx : p x = 0) :
    p.lTensor S (t + z ⊗ₜ[ℂ] x) = 0 := by
  simp [h, hx]

end BMSZ.Theory.LeviExtension.Effective
