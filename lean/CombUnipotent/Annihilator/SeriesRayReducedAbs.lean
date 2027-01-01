import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayReduced
import CombUnipotent.Annihilator.SeriesRayBit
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

/-- Taking absolute values eliminates the common sign. -/
theorem ray_reduced_abs (s r : Bool) (u v : ℝ) :
    rayCorrection s r u v = abs (1 - raySign s * raySign r * Real.exp (v - u)) := by
  rw [rayCorrection, ← ray_reduced s r u v, abs_mul, ray_bit, one_mul]

end BMSZ.Counting.Continuation.AV.Packet
