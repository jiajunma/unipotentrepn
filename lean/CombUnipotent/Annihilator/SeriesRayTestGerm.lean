import CombUnipotent.Annihilator.SeriesRayOperators
import CombUnipotent.Annihilator.SeriesRayStepsGerm

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {β : Type} [Fintype β]

/-- The full differential test depends only on the germ. -/
theorem ray_test_germ
    (ls : List ℂ)
    (F G : (ι → ℝ) → ℂ)
    (u : ι → ℝ)
    (h : F =ᶠ[𝓝 u] G) :
    rayTest ls F u = rayTest ls G u := by
  exact (ray_steps_germ (rayTests ι ls) F G u h).eq_of_nhds

end BMSZ.Counting.Continuation.AV.Packet
