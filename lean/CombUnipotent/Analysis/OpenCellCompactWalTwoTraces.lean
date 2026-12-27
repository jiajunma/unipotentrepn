import CombUnipotent.Analysis.OpenCellCompactWalTransform

/-! # The trace identities behind the dimension of the Siegel radical -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory Filter Topology
open scoped Classical InnerProductSpace Matrix

namespace Compact.Siegel
namespace Radical
open ContinuousLinearMap
variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
local notation "Mat" => (D →L[ℝ] D)

theorem trace_twist (A : Mat) : LinearMap.trace ℝ _ (twist A) = tr A ^ 2 := by
  rw [← LinearMap.trace_conj' (twist A) coord,coord_trace,← coord_tr,pow_two]
  simp only [coord_twist,entry,Matrix.transpose_apply,Matrix.trace,Matrix.diag_apply,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem trace_twist_flip (A : Mat) :
    LinearMap.trace ℝ _ (twist A * flip D) = tr (A*A) := by
  rw [← LinearMap.trace_conj' (twist A * flip D) coord,coord_trace,← coord_tr,coord_mul]
  simp only [coord_twist_flip,Matrix.transpose_single,entry,Matrix.transpose_apply,
    Matrix.trace,Matrix.diag_apply]
  simp only [Matrix.mul_apply]

theorem tr_one : tr (1 : Mat) = Module.finrank ℝ D :=
  LinearMap.trace_id ℝ D

omit [FiniteDimensional ℝ D] in
theorem tr_mul (A B : Mat) : tr (A*B) = tr (B*A) :=
  LinearMap.trace_mul_comm ℝ A.toLinearMap B.toLinearMap

omit [FiniteDimensional ℝ D] in
theorem tr_smul (a : ℝ) (A : Mat) : tr (a • A) = a * tr A :=
  map_smul (LinearMap.trace ℝ D) a A.toLinearMap

omit [FiniteDimensional ℝ D] in
theorem tr_neg (A : Mat) : tr (-A) = -tr A :=
  map_neg (LinearMap.trace ℝ D) A.toLinearMap

theorem tr_anti (A B : Mat) (h : A*B = -(B*A)) (hB : B*adjoint B = 1)
    (hB' : adjoint B*B = 1) :
    tr A = 0 := by
  have hz := tr_mul B (A*adjoint B)
  rw [← mul_assoc,← neg_eq_iff_eq_neg.mpr h,neg_mul,mul_assoc,hB,mul_one,
    mul_assoc,hB',mul_one,tr_neg] at hz
  linarith

end Radical
end Compact.Siegel
end BMSZ.Analysis.OpenCell
