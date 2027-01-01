import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayMarkEquiv
import CombUnipotent.Annihilator.SeriesRayInclusionEquiv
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

/-- Every selected axis matches one signed position, with multiplicities. -/
theorem ray_support_equiv
    (m l : Fin n → ℕ)
    (e : ι ≃ raySlots (raySize m l)) :
    ∃ f : ↥(raySupport m l e) ≃ signedSlots m, ∀ i, rayInclusion m l (f i) = e i.val := by
  obtain ⟨g, hg⟩ := ray_mark_equiv (raySize m l) e (rayMark m l)
  obtain ⟨f, hf⟩ := ray_inclusion_equiv m l
  refine ⟨g.trans f, ?_⟩
  intro i
  exact (hf (g i)).trans (hg i)

end BMSZ.Counting.Continuation.AV.Packet
