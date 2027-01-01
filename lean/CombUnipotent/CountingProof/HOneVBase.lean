import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneBarOne
import CombUnipotent.CountingProof.HOneVStd
import CombUnipotent.CountingProof.HOneVZero

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The identity standard vector is already a column. -/
theorem isColumn_one : IsColumn cs 1 (standard (1 : W)) := by
  refine ⟨bar_one cs, ?_, ?_, ?_⟩
  · rw [standard_entry, if_pos rfl]
  · intro z hz
    have hne : (1 : W) ≠ z := by
      intro h
      apply hz
      rw [← h]
      exact bruhat_refl cs 1
    rw [standard_entry, if_neg hne]
  · intro z hz
    have hne : (1 : W) ≠ z := fun h => hz h.symm
    rw [standard_entry, if_neg hne]
    exact strictPowers_zero

end BMSZ.Counting.Hecke
