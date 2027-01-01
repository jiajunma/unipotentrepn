import CombUnipotent.Annihilator.SeriesRayOperators

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {β : Type} [Fintype β]

/-- Ordered gaps eventually give a strict inequality. -/
theorem ray_eventual_pair
    (k : β → ℕ)
    (e : ι ≃ raySlots k)
    (δ : ι → Bool)
    (a b : ι → ℝ)
    (h : rayOrder k e δ a b)
    (z : β)
    (i j : Fin (k z + 1))
    (hij : i < j) :
    ∀ᶠ t in atTop, rayArguments k e δ (axisPath a b t) z j < rayArguments k e δ (axisPath a b t) z i := by
  apply ((h z i j hij).eventually (eventually_gt_atTop (0 : ℝ))).mono
  intro t ht
  exact sub_pos.mp ht

end BMSZ.Counting.Continuation.AV.Packet
