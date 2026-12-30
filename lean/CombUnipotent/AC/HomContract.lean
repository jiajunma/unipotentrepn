import CombUnipotent.Theory.GoodIntegralOscillatorMotionPartial
import CombUnipotent.AC.HomSigns

/-! # Dual contraction after a change of basis -/

namespace BMSZ.AC.TypeA.HomCompact
open BMSZ
open MvPolynomial Matrix Module
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
open scoped Classical
set_option maxHeartbeats 600000

/-- The paired sum is unchanged by dual matrices. -/
theorem dual_contraction {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    (A B : Matrix ι ι ℂ) (h : A * Bᵀ = 1) (f : ι → ι → V) :
  (∑ a, ∑ i, ∑ j, (A i a * B j a) • f i j) = ∑ i, f i i := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have hs (j : ι) : (∑ a, A i a * B j a) = (A * Bᵀ) i j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [hs, h, Matrix.one_apply]
  simp

end BMSZ.AC.TypeA.HomCompact
