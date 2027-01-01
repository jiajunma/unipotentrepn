import CombUnipotent.Annihilator.SeriesRayOperators
import CombUnipotent.Annihilator.SeriesRayBlockNearby

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {β : Type} [Fintype β]

/-- All the blocks retain their strict order on the same neighbourhood. -/
theorem ray_chamber_open
    (k : β → ℕ)
    (e : ι ≃ raySlots k)
    (δ : ι → Bool)
    (u : ι → ℝ)
    (h : ∀ z, StrictAnti (rayArguments k e δ u z)) :
    ∀ᶠ v in 𝓝 u, ∀ z, StrictAnti (rayArguments k e δ v z) := by
  apply Filter.eventually_all.mpr
  intro z
  exact ray_block_nearby k e δ u z (h z)

end BMSZ.Counting.Continuation.AV.Packet
