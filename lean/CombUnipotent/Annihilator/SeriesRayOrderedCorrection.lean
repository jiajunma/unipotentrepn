import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayReducedAbs
import CombUnipotent.Annihilator.SeriesRayReducedNonneg
import CombUnipotent.Annihilator.SeriesRayPlacement
import CombUnipotent.Annihilator.SeriesRayMarks

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- The absolute value drops on the ordered half chamber. -/
theorem ray_ordered_correction
    (s r : Bool)
    (u v : ℝ)
    (h : v ≤ u) :
    rayCorrection s r u v = 1 - raySign s * raySign r * Real.exp (v - u) := by
  rw [ray_reduced_abs, abs_of_nonneg (ray_reduced_nonneg s r u v h)]

end BMSZ.Counting.Continuation.AV.Packet
