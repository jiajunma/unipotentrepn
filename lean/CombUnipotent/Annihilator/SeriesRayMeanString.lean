import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayMeanCenter
import CombUnipotent.Annihilator.SeriesRayFrequencyAt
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

/-- The actual exponent vector of a determinant term. -/
theorem ray_mean_string
    (u : Fin (n + 1) → ℝ)
    (π : Equiv.Perm (Fin (n + 1))) :
    rayPowerLog u π - rayMeanLog u = rayPairing (rayFrequency π) u := by
  rw [ray_mean_center]
  unfold rayPairing
  rw [← Equiv.sum_comp π (fun j ↦ rayFrequency π j * u j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [ray_frequency_at]

end BMSZ.Counting.Continuation.AV.Packet
