import CombUnipotent.Annihilator.SeriesRayOperators
import CombUnipotent.Annihilator.SeriesRayArgumentContinuous

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {β : Type} [Fintype β]

/-- A strict pair of logarithms stays ordered in a neighbourhood. -/
theorem ray_order_nearby
    (k : β → ℕ)
    (e : ι ≃ raySlots k)
    (δ : ι → Bool)
    (u : ι → ℝ)
    (z : β)
    (i j : Fin (k z + 1))
    (h : rayArguments k e δ u z j < rayArguments k e δ u z i) :
    ∀ᶠ v in 𝓝 u, rayArguments k e δ v z j < rayArguments k e δ v z i := by
  exact (ray_argument_continuous k e δ z j).continuousAt.eventually_lt (ray_argument_continuous k e δ z i).continuousAt h

end BMSZ.Counting.Continuation.AV.Packet
