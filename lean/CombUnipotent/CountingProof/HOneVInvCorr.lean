import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVInvSet
import CombUnipotent.CountingProof.HOneVInvColumn
import CombUnipotent.CountingProof.HOneVInvEntry
import CombUnipotent.CountingProof.HOneVInvTerm

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Transfer the whole correction sum to the right. -/
theorem inverse_correction (i : B) (x : W) :
    invertIndex W (correction cs i x⁻¹ (canonical cs x⁻¹) (canonical cs)) =
      rightCorrection cs i x := by
  unfold correction rightCorrection
  rw [map_sum]
  symm
  refine Finset.sum_bij (fun z _ => z⁻¹) ?_ ?_ ?_ ?_
  · intro z hz
    exact (inverse_mem_descentSet cs i x z).mpr hz
  · intro a ha b hb h
    exact inv_injective h
  · intro z hz
    refine ⟨z⁻¹, ?_, ?_⟩
    · apply (inverse_mem_descentSet cs i x z⁻¹).mp
      simpa only [inv_inv] using hz
    · simp only [inv_inv]
  · intro z hz
    rw [map_zsmul, canonical_inverse cs (z⁻¹), canonical_inverse_entry cs x z]
    simp only [inv_inv]

end BMSZ.Counting.Hecke
