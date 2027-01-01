import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayModePairing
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

/-- Combine one exponential and one coefficient from each block. -/
theorem ray_mode_product (k : β → ℕ) (e : ι ≃ raySlots k)
    (δ : ι → Bool) (s : ι → Bool) (π : rayMode k) (u : ι → ℝ) :
    (∏ z, rayModeSign (raySigns k e s z) (π z) * Real.exp (rayPairing (rayFrequency (π z)) (rayArguments k e δ u z))) =
      rayModeCoefficient k e s π * Real.exp (rayPairing (rayPlaced k e δ π) u) := by
  rw [Finset.prod_mul_distrib, ← ray_mode_pairing k e δ π u, ← Real.exp_sum] <;> rfl

end BMSZ.Counting.Continuation.AV.Packet
