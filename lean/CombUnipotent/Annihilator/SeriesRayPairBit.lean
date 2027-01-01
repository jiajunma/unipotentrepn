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

/-- The product of any two signs is one of the two signs. -/
theorem ray_pair_bit (s r : Bool) : raySign s * raySign r = 1 ∨ raySign s * raySign r = -1 := by
  cases s <;> cases r <;> simp [raySign]

end BMSZ.Counting.Continuation.AV.Packet
