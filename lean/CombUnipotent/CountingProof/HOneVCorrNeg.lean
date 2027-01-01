import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneVCSum
import CombUnipotent.CountingProof.HOneVCInt
import CombUnipotent.CountingProof.HOneVSZero

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- No negative powers in the correction term. -/
theorem correction_negative (i : B) (x : W) (f : Regular W) (F : W → Regular W) (hF : ∀ z ∈ descentSet cs i x, IsColumn cs z (F z)) (w : W) (n : ℤ) (hn : n < 0) : (correction cs i x f F w).coeff n = 0 := by
  unfold correction
  rw [regular_sum_coeff]
  apply Finset.sum_eq_zero
  intro z hz
  rw [regular_zsmul_coeff, column_negative cs (hF z hz) w n hn, mul_zero]

end BMSZ.Counting.Hecke
