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

/-- A zero or positive entry retains its axis. -/
theorem ray_flip_positive (k : β → ℕ) (e : ι ≃ raySlots k) (i : ι)
    (h : 0 ≤ rayEntry k (e i)) : raySign (rayFlip k e i) = 1 := by
  have h' : ¬ rayEntry k (e i) < 0 := not_lt.mpr h
  simp [rayFlip, raySign, h']

end BMSZ.Counting.Continuation.AV.Packet
