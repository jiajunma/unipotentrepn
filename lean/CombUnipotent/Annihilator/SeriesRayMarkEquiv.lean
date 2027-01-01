import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayMarkImage
import CombUnipotent.Annihilator.SeriesRayMarkInverse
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

/-- The placement restricts to an equivalence of the selected positions. -/
theorem ray_mark_equiv
    (k : β → ℕ) (e : ι ≃ raySlots k)
    (σ : β → Bool) :
    ∃ f : ↥(rayMask k e σ) ≃ (rayMarked k σ), ∀ i, (f i).val = e i.val := by
  refine ⟨{
    toFun := fun i => ⟨e i.val, ray_mark_image k e σ i⟩
    invFun := fun p => ⟨e.symm p.val, ray_mark_inverse k e σ p⟩
    left_inv := ?_
    right_inv := ?_
  }, ?_⟩
  · intro i
    apply Subtype.ext
    exact e.symm_apply_apply i.val
  · intro p
    apply Subtype.ext
    exact e.apply_symm_apply p.val
  · intro i
    rfl

end BMSZ.Counting.Continuation.AV.Packet
