import CombUnipotent.Annihilator.SeriesRayOperators
import CombUnipotent.Annihilator.SeriesRayShiftAt

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {β : Type} [Fintype β]

/-- A germ equality restricts to each coordinate line. -/
theorem ray_shift_local (i : ι) (F G : (ι → ℝ) → ℂ) (u : ι → ℝ)
    (h : F =ᶠ[𝓝 u] G) :
    (fun t ↦ F (rayShift i u t)) =ᶠ[𝓝 0] (fun t ↦ G (rayShift i u t)) := by
  exact h.comp_tendsto (ray_shift_at i u)

end BMSZ.Counting.Continuation.AV.Packet
