import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayBlock

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}

/-- The real sign always has absolute value one. -/
theorem ray_bit (s : Bool) : |raySign s| = 1 := by cases s <;> simp [raySign]

end BMSZ.Counting.Continuation.AV.Packet
