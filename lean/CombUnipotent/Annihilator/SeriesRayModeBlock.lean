import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayExpansion
import CombUnipotent.Annihilator.SeriesRayMeanString
import CombUnipotent.Annihilator.SeriesRayModes

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000
variable {n : ℕ}
set_option synthInstance.maxHeartbeats 220000

/-- The exact exponential expansion on each ordered block. -/
theorem ray_mode_block
    (s : Fin (n + 1) → Bool)
    (u : Fin (n + 1) → ℝ)
    (h : Antitone u) :
    rayBlock s u = ∑ π : Equiv.Perm (Fin (n + 1)), rayModeSign s π * Real.exp (rayPairing (rayFrequency π) u) := by
  rw [ray_expansion s u h]
  apply Finset.sum_congr rfl
  intro π _
  rw [ray_mean_string u π]
  rfl

end BMSZ.Counting.Continuation.AV.Packet
