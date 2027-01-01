import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayInclusionEntry
import CombUnipotent.Annihilator.SeriesRayPlacement
import CombUnipotent.Annihilator.SeriesRayMarks

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000
variable {n : ℕ}

/-- Reading a signed position recovers the original height on its axis. -/
theorem ray_support_read (m l : Fin n → ℕ)
    (e : ι ≃ raySlots (raySize m l)) (A : ι → ℕ)
    (h : ∀ i, A i = rayHeight (raySize m l) (e i))
    (i : ι) (y : signedSlots m)
    (hy : rayInclusion m l y = e i) :
    A i = signedEntry m y := by
  rw [h i, ← hy, ray_inclusion_entry]

end BMSZ.Counting.Continuation.AV.Packet
