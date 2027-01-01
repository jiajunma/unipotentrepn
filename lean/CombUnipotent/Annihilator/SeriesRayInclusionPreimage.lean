import CombUnipotent.Annihilator.SeriesRayData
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

/-- Every marked position comes from the signed part. -/
theorem ray_inclusion_preimage (m l : Fin n → ℕ)
    (u : rayMarked (raySize m l) (rayMark m l)) :
    ∃ y : signedSlots m, rayInclusion m l y = u.val := by
  rcases u with ⟨⟨z, j⟩, h⟩
  cases z with
  | inl z =>
      rcases z with ⟨k, c⟩
      refine ⟨⟨k, ⟨c, j⟩⟩, rfl⟩
  | inr z =>
      simp [rayMark] at h

end BMSZ.Counting.Continuation.AV.Packet
