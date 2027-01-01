import CombUnipotent.Annihilator.SeriesRayData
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

/-- The real sign agrees with the complex cube sign. -/
theorem ray_bit_cast (s : ι → Bool) (i : ι) :
    ((raySign (s i) : ℝ) : ℂ) = cubeSign s i := by
  cases h : s i <;> simp [raySign, cubeSign, h]

end BMSZ.Counting.Continuation.AV.Packet
