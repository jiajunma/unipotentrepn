import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayMeanTotal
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

/-- Permuting the positions preserves the logarithm of the denominator. -/
theorem ray_mean_permute (u : Fin (n + 1) → ℝ) (π : Equiv.Perm (Fin (n + 1))) : rayMeanLog u = ∑ i, ((n : ℝ) / 2) * u (π i) := by
  rw [ray_mean_total u]
  exact (Equiv.sum_comp π (fun i ↦ ((n : ℝ) / 2) * u i)).symm

end BMSZ.Counting.Continuation.AV.Packet
