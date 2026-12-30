import CombUnipotent.Theory.GoodIntegralOscillatorMotionPartial
import CombUnipotent.AC.HomSigns

/-! # The dual change of a partial derivative -/

namespace BMSZ.AC.TypeA.HomCompact
open BMSZ
open MvPolynomial Matrix Module
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
open scoped Classical
set_option maxHeartbeats 600000

/-- Contract the existing polynomial chain rule with a dual matrix. -/
theorem pull_partial {ι : Type} [Fintype ι] (A B : Matrix ι ι ℂ) (h : Aᵀ * B = 1) (i : ι) (p : Poly ι) :
  Motion.apply A (pderiv i p) = ∑ j, B j i • pderiv j (Motion.apply A p) := by
  classical
  have hsum : ∀ k : ι, (∑ j, B j i * A j k) = if k = i then 1 else 0 := by
    intro k
    have hk := congrArg (fun M : Matrix ι ι ℂ => M k i) h
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, mul_comm] using hk
  symm
  calc
    (∑ j, B j i • pderiv j (Motion.apply A p)) =
        ∑ j, ∑ k, (B j i * A j k) • Motion.apply A (pderiv k p) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Motion.chain A j p, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [mul_smul]
    _ = ∑ k, ∑ j, (B j i * A j k) • Motion.apply A (pderiv k p) := by
      rw [Finset.sum_comm]
    _ = ∑ k, (∑ j, B j i * A j k) • Motion.apply A (pderiv k p) := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.sum_smul]
    _ = Motion.apply A (pderiv i p) := by
      simp_rw [hsum]
      simp

end BMSZ.AC.TypeA.HomCompact
