import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayGridLog
import CombUnipotent.Annihilator.SeriesRayBlock

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}

/-- The exponent for a block indexed by length minus one. -/
theorem ray_grid_value (u : Fin (n + 1) → ℝ) :
    rayBlockLog u = ∑ i : Fin (n + 1), ((n : ℝ) - 2 * (i.val : ℝ)) * u i / 2 := by
  rw [ray_grid_log u]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_add, Nat.cast_one]
  ring

end BMSZ.Counting.Continuation.AV.Packet
