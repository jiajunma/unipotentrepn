import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayMeanPermute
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

/-- The ordered powers have a common centering term. -/
theorem ray_mean_center (u : Fin (n + 1) → ℝ) (π : Equiv.Perm (Fin (n + 1))) : rayPowerLog u π - rayMeanLog u = ∑ i, ((i.val : ℝ) - (n : ℝ) / 2) * u (π i) := by
  unfold rayPowerLog
  rw [ray_mean_permute u π, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end BMSZ.Counting.Continuation.AV.Packet
