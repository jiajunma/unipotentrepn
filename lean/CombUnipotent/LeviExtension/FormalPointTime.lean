import CombUnipotent.LeviExtension.FormalPointPair
import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartBase
import CombUnipotent.LeviExtension.EffectiveEntry

/-! # The none entry reads the pure tensor coefficient z -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X S R : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R]
    (U : Submodule ℂ X) (D : S ⊗[ℂ] ↥U) (z : S)

/-- The none entry reads the pure tensor coefficient z. -/
theorem formal_point_time : read (matrixChartEntry U none) ((LinearMap.inl ℂ ↥U ℂ).lTensor S D + z ⊗ₜ[ℂ] ((0 : ↥U), (1 : ℂ))) = z := by
  classical
  have hcomp : (matrixChartEntry U none).comp (LinearMap.inl ℂ ↥U ℂ) = 0 := by
    ext w
    solve
      | simp [matrixChartEntry]
      | simp
      | aesop
  have hval : matrixChartEntry U none ((0 : ↥U), (1 : ℂ)) = 1 := by
    solve
      | simp [matrixChartEntry]
      | simp
      | aesop
  have hread : read (0 : Dual ℂ ↥U) D = 0 := by
    induction D using TensorProduct.induction_on with
    | zero =>
        solve
          | simp
          | simp [read]
    | tmul a w =>
        solve
          | simp [read_pure]
          | simp [read]
    | add x y hx hy =>
        solve
          | simp [map_add, hx, hy]
          | simp [hx, hy]
  rw [formal_point_pair, hcomp, hread, hval]
  simp

end BMSZ.Theory.LeviExtension.Effective
