import CombUnipotent.Orbit.Eigenflag.Variation
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.Orbit.Eigenflag.RegularExpansion
import CombUnipotent.Orbit.Eigenflag.ProjectedValue

/-! # Regularity of each coordinate functional gives the required power series -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {E V σ ι : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Fintype ι] [DecidableEq ι]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (b : V ≃ₗ[ℂ] (ι → ℂ)) (F : E → V)
variable (z : ι → MvPowerSeries σ ℂ)

/-- Regularity of each coordinate functional gives the required power series. -/
theorem cayley_path_coordinates (h : regular_vector e F) :
    ∃ z : ι → MvPowerSeries σ ℂ, ∀ i, rational_value e MvPowerSeries.X (fun y ↦ b (F y) i) (z i) := by
  classical
  unfold regular_vector at h
  have H : ∀ i : ι, ∃ d : MvPowerSeries σ ℂ,
      rational_value e MvPowerSeries.X (fun y ↦ b (F y) i) d := by
    intro i
    have hr := h ((LinearMap.proj i).comp b.toLinearMap)
    have heq : (fun y ↦ ((LinearMap.proj i).comp b.toLinearMap) (F y)) =
        (fun y ↦ b (F y) i) := by
      funext y
      rfl
    rw [heq] at hr
    exact hr.evaluate (local_point.series σ)
  choose z hz using H
  exact ⟨z, hz⟩

end BMSZ.Theory.LeviExtension.Effective
