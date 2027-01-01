import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayInclusionPreimage
import CombUnipotent.Annihilator.SeriesRayInclusionInjective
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

/-- A marked position has exactly one source in the signed strings. -/
theorem ray_inclusion_unique (m l : Fin n → ℕ)
    (u : rayMarked (raySize m l) (rayMark m l)) :
    ∃! y : signedSlots m, rayInclusion m l y = u.val := by
  obtain ⟨y, hy⟩ := ray_inclusion_preimage m l u
  refine ⟨y, hy, ?_⟩
  intro y₂ hy₂
  exact ray_inclusion_injective m l (hy₂.trans hy.symm)

end BMSZ.Counting.Continuation.AV.Packet
