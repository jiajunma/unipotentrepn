import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayModeTerm
import CombUnipotent.Annihilator.SeriesRayReindex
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

/-- Reindex the block logarithms on the original axes. -/
theorem ray_mode_pairing
    (k : β → ℕ) (e : ι ≃ raySlots k)
    (δ : ι → Bool)
    (π : rayMode k)
    (u : ι → ℝ) :
    (∑ z, rayPairing (rayFrequency (π z)) (rayArguments k e δ u z)) = rayPairing (rayPlaced k e δ π) u := by
  unfold rayPairing
  rw [← ray_reindex k e (fun i ↦ rayPlaced k e δ π i * u i)]
  exact Finset.sum_congr rfl (fun z _ ↦
    Finset.sum_congr rfl (fun j _ ↦ ray_mode_term k e δ π u z j))

end BMSZ.Counting.Continuation.AV.Packet
