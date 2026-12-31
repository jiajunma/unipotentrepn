import CombUnipotent.Orbit.Eigenflag.Variation
import CombUnipotent.LeviExtension.CayleyPathPoint
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.ProjectedValue

/-! # Uniqueness after mapping identifies the second component with l x -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (F : E → V)
    (D : MvPowerSeries σ ℂ ⊗[ℂ] V)

/-- Uniqueness after mapping identifies the second component with l x. -/
theorem cayley_path_value
    (hD : ∀ l : Dual ℂ V, rational_value e MvPowerSeries.X (fun y ↦ l (F y)) (read l D))
    (u : MvPowerSeries σ ℂ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ)
    (x : V)
    (h : variation e (fun j : σ ↦ u (MvPowerSeries.X j)) F x) :
    ∀ l : Dual ℂ V, (u (read l D)).snd = l x := by
  intro l
  have hEq := rational_value.unique (local_point.series σ |>.map u) ((hD l).map u) (h l)
  exact congrArg TrivSqZeroExt.snd hEq

end BMSZ.Theory.LeviExtension.Effective
