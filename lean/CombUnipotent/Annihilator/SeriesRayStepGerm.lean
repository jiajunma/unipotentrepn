import CombUnipotent.Annihilator.SeriesRayOperators
import CombUnipotent.Annihilator.SeriesRayStepLocal

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {β : Type} [Fintype β]

/-- One factor preserves equality on a neighbourhood. -/
theorem ray_step_germ (p : ι × ℂ) (F G : (ι → ℝ) → ℂ) (u : ι → ℝ)
    (h : F =ᶠ[𝓝 u] G) : rayStep p F =ᶠ[𝓝 u] rayStep p G := by
  exact h.eventuallyEq_nhds.mono fun v hv => ray_step_local p F G v hv

end BMSZ.Counting.Continuation.AV.Packet
