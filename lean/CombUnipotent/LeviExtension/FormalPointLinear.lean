import CombUnipotent.LeviExtension.MatrixDualReadAdd
import CombUnipotent.LeviExtension.MatrixDualReadScalar
import CombUnipotent.LeviExtension.MatrixChartValue
import CombUnipotent.LeviExtension.MatrixChartBase

/-! # The functional read map is linear -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X S R ι : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R]
    [Fintype ι] [DecidableEq ι] (b : X ≃ₗ[ℂ] (ι → ℂ)) (t : S ⊗[ℂ] X)

/-- The functional read map is linear. -/
theorem formal_point_linear : ∃ d : Dual ℂ X →ₗ[ℂ] S, ∀ l, d l = read l t := by
  exact ⟨{ toFun := fun l => read l t, map_add' := fun l m => matrix_dual_read_add l m t, map_smul' := fun c l => matrix_dual_read_scalar c l t }, fun l => rfl⟩

end BMSZ.Theory.LeviExtension.Effective
