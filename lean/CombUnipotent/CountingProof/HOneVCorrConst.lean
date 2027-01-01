import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneVCSum
import CombUnipotent.CountingProof.HOneVCInt
import CombUnipotent.CountingProof.HOneVConst

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Only the matching index contributes to the constant term. -/
theorem correction_constant (i : B) (x : W) (f : Regular W) (F : W → Regular W) (hF : ∀ z ∈ descentSet cs i x, IsColumn cs z (F z)) (w : W) :
    (correction cs i x f F w).coeff 0 =
      if w ∈ descentSet cs i x then (f w).coeff 1 else 0 := by
  classical
  unfold correction
  rw [regular_sum_coeff]
  trans (∑ z ∈ descentSet cs i x, (f z).coeff 1 * (if z = w then 1 else 0))
  · apply Finset.sum_congr rfl
    intro z hz
    rw [regular_zsmul_coeff, column_constant cs (hF z hz) w]
  · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']

end BMSZ.Counting.Hecke
