import CombUnipotent.Annihilator.SeriesRayOperators
import CombUnipotent.Annihilator.SeriesRayEventualChamber
import CombUnipotent.Annihilator.SeriesRayModeGerm

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {β : Type} [Fintype β]

/-- Use the exact alternant throughout a neighbourhood before differentiating. -/
theorem ray_eventual_germ
    (k : β → ℕ)
    (e : ι ≃ raySlots k)
    (δ : ι → Bool)
    (s : ι → Bool)
    (a b : ι → ℝ)
    (h : rayOrder k e δ a b) :
    ∀ᶠ t in atTop, rayFactors k e δ s =ᶠ[𝓝 (axisPath a b t)] rayModeSum k e δ s := by
  refine (ray_eventual_chamber k e δ a b h).mono (fun t ht ↦ ?_)
  exact ray_mode_germ k e δ s (axisPath a b t) ht

end BMSZ.Counting.Continuation.AV.Packet
