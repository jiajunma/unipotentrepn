import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayBlock

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}

/-- The reversed gap tends to negative infinity. -/
theorem ray_reverse (u v : ℝ → ℝ)
    (h : Tendsto (fun t ↦ u t - v t) atTop atTop) :
    Tendsto (fun t ↦ v t - u t) atTop atBot := by
  apply tendsto_atBot.2
  intro m
  filter_upwards [h.eventually (eventually_ge_atTop (-m))] with t ht
  linarith

end BMSZ.Counting.Continuation.AV.Packet
