import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRaySignedDifference
import CombUnipotent.Annihilator.SeriesRayUpGap
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- The leading coefficient orders any two distinct signed entries. -/
theorem ray_signed_gap
    (δ : ι → Bool)
    (a b : ι → ℝ)
    (i j : ι)
    (h : (raySign (δ j)) * a j < (raySign (δ i)) * a i) :
    Tendsto (fun t : ℝ ↦ (raySign (δ i)) * axisPath a b t i - (raySign (δ j)) * axisPath a b t j) atTop atTop := by
  have heq : (fun t : ℝ ↦ (raySign (δ i)) * axisPath a b t i -
      (raySign (δ j)) * axisPath a b t j) =
      (fun t : ℝ ↦ 2 * (t ^ 2 * ((raySign (δ i)) * a i -
        (raySign (δ j)) * a j) +
        t * ((raySign (δ i)) * b i - (raySign (δ j)) * b j))) := by
    funext t
    exact ray_signed_difference δ a b i j t
  rw [heq]
  exact ray_up_gap ((raySign (δ i)) * a i) ((raySign (δ j)) * a j)
    ((raySign (δ i)) * b i) ((raySign (δ j)) * b j) h

end BMSZ.Counting.Continuation.AV.Packet
