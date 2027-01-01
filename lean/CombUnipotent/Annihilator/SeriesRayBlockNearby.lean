import CombUnipotent.Annihilator.SeriesRayOperators
import CombUnipotent.Annihilator.SeriesRayOrderNearby

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {β : Type} [Fintype β]

/-- A strict block order is an open condition. -/
theorem ray_block_nearby
    (k : β → ℕ) (e : ι ≃ raySlots k) (δ : ι → Bool) (u : ι → ℝ)
    (z : β) (h : StrictAnti (rayArguments k e δ u z)) :
    ∀ᶠ v in 𝓝 u, StrictAnti (rayArguments k e δ v z) := by
  change ∀ᶠ v in 𝓝 u, ∀ i j : Fin (k z + 1), i < j →
    rayArguments k e δ v z j < rayArguments k e δ v z i
  apply Filter.eventually_all.mpr
  intro i
  apply Filter.eventually_all.mpr
  intro j
  by_cases hij : i < j
  · exact (ray_order_nearby k e δ u z i j (h hij)).mono (fun _ hv _ ↦ hv)
  · exact Filter.Eventually.of_forall (fun _ hv ↦ (hij hv).elim)

end BMSZ.Counting.Continuation.AV.Packet
