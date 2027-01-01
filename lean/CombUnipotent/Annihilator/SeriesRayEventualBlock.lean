import CombUnipotent.Annihilator.SeriesRayOperators
import CombUnipotent.Annihilator.SeriesRayEventualPair

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {β : Type} [Fintype β]

/-- The whole block is eventually strictly ordered along the path. -/
theorem ray_eventual_block (k : β → ℕ)
    (e : ι ≃ raySlots k)
    (δ : ι → Bool)
    (a b : ι → ℝ)
    (h : rayOrder k e δ a b)
    (z : β) :
    ∀ᶠ t in atTop, StrictAnti (rayArguments k e δ (axisPath a b t) z) := by
  change ∀ᶠ t in atTop, ∀ i j : Fin (k z + 1), i < j →
    rayArguments k e δ (axisPath a b t) z j < rayArguments k e δ (axisPath a b t) z i
  apply Filter.eventually_all.mpr
  intro i
  apply Filter.eventually_all.mpr
  intro j
  by_cases hij : i < j
  · exact (ray_eventual_pair k e δ a b h z i j hij).mono (fun _ hv _ ↦ hv)
  · exact Filter.Eventually.of_forall (fun _ hv ↦ (hij hv).elim)

end BMSZ.Counting.Continuation.AV.Packet
