import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Descent eigenvectors are closed under the correction sum. -/
theorem correction_shifted (i : B) (x : W) (f : Regular W) (F : W → Regular W) (a : Scalars)
    (h : ∀ z ∈ descentSet cs i x, shifted cs i (F z) = a • F z) :
    shifted cs i (correction cs i x f F) = a • correction cs i x f F := by
  classical
  unfold correction
  rw [map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [map_zsmul, h z hz]
  exact smul_comm _ _ _

end BMSZ.Counting.Hecke
