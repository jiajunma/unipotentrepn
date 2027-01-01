import CombUnipotent.Annihilator.SeriesRayOperators
import CombUnipotent.Annihilator.SeriesRayChamberOpen
import CombUnipotent.Annihilator.SeriesRayModeExact

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {β : Type} [Fintype β]

/-- Replace all normalized factors by the exponential polynomial locally. -/
theorem ray_mode_germ
    (k : β → ℕ)
    (e : ι ≃ raySlots k)
    (δ : ι → Bool)
    (s : ι → Bool)
    (u : ι → ℝ)
    (h : ∀ z, StrictAnti (rayArguments k e δ u z)) :
    rayFactors k e δ s =ᶠ[𝓝 u] rayModeSum k e δ s := by
  exact (ray_chamber_open k e δ u h).mono fun v hv ↦
    ray_mode_exact k e δ s v (fun z ↦ (hv z).antitone)

end BMSZ.Counting.Continuation.AV.Packet
