import CombUnipotent.Annihilator.SeriesRayOperators
import CombUnipotent.Annihilator.SeriesRayShiftLocal

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {β : Type} [Fintype β]

/-- One differential factor depends only on the germ at the chosen point. -/
theorem ray_step_local (p : ι × ℂ) (F G : (ι → ℝ) → ℂ) (u : ι → ℝ) (h : F =ᶠ[𝓝 u] G) : rayStep p F u = rayStep p G u := by
  simp only [rayStep]
  rw [(ray_shift_local p.1 F G u h).deriv.deriv_eq, h.eq_of_nhds]

end BMSZ.Counting.Continuation.AV.Packet
