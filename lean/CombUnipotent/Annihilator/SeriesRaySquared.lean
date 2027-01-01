import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayBlock

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}

/-- The square of the real sign is one. -/
theorem ray_squared (s : Bool) : raySign s ^ 2 = 1 := by
  cases s <;> simp [raySign]

end BMSZ.Counting.Continuation.AV.Packet
