import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayInclusionMark
import CombUnipotent.Annihilator.SeriesRayInclusionInjective
import CombUnipotent.Annihilator.SeriesRayInclusionPreimage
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

/-- Identify precisely the signed strings among all the positions. -/
theorem ray_inclusion_equiv
    (m l : Fin n → ℕ) :
    ∃ f : (rayMarked (raySize m l) (rayMark m l)) ≃ signedSlots m, ∀ u, rayInclusion m l (f u) = u.val := by
  let g : signedSlots m → rayMarked (raySize m l) (rayMark m l) :=
    fun y ↦ ⟨rayInclusion m l y, ray_inclusion_mark m l y⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      apply ray_inclusion_injective m l
      exact congrArg Subtype.val hab
    · intro u
      obtain ⟨y, hy⟩ := ray_inclusion_preimage m l u
      refine ⟨y, Subtype.ext ?_⟩
      exact hy
  let h := Equiv.ofBijective g hg
  refine ⟨h.symm, ?_⟩
  intro u
  exact congrArg Subtype.val (h.apply_symm_apply u)

end BMSZ.Counting.Continuation.AV.Packet
