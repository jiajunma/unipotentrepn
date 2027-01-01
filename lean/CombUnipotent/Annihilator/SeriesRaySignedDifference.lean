import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- Separate the signed difference into its two coefficients. -/
theorem ray_signed_difference (δ : ι → Bool) (a b : ι → ℝ) (i j : ι) (t : ℝ) :
    (raySign (δ i)) * axisPath a b t i - (raySign (δ j)) * axisPath a b t j =
      2 * (t ^ 2 * ((raySign (δ i)) * a i - (raySign (δ j)) * a j) +
        t * ((raySign (δ i)) * b i - (raySign (δ j)) * b j)) := by
  unfold axisPath
  ring

end BMSZ.Counting.Continuation.AV.Packet
