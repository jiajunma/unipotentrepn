import CombUnipotent.Orbit.Eigenflag.Variation
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.ProjectedValue

/-! # Constant-coefficient evaluation kills each variable after application of u -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (F : E → V)
    (D : MvPowerSeries σ ℂ ⊗[ℂ] V)

/-- Constant-coefficient evaluation kills each variable after application of u. -/
theorem cayley_path_zero (u : MvPowerSeries σ ℂ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ) (hu : ∀ a : MvPowerSeries σ ℂ, (u a).fst = origin σ ℂ a) : ∀ j : σ, (u (MvPowerSeries.X j)).fst = 0 := by
  classical
  intro j
  exact (hu (MvPowerSeries.X j)).trans (MvPowerSeries.constantCoeff_X j)

end BMSZ.Theory.LeviExtension.Effective
