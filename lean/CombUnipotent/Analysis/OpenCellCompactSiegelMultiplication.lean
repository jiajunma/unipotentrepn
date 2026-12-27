import CombUnipotent.Analysis.OpenCellCompactSiegelSpace

/-! # Left, right and congruence actions on block spaces -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
namespace Siegel
open ContinuousLinearMap
variable {U I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
namespace Datum
variable (D : Datum I U)

def left (A : D.levi) : D.levi →L[ℝ] D.levi :=
  ((ContinuousLinearMap.mul ℝ (U →L[ℝ] U)) A.val).restrict (fun _ h ↦ D.mul_mem A.prop h)

def right (A : D.levi) : D.levi →L[ℝ] D.levi :=
  ((ContinuousLinearMap.mul ℝ (U →L[ℝ] U)).flip A.val).restrict (fun _ h ↦ D.mul_mem h A.prop)

def change (A : D.levi) : D.rad →L[ℝ] D.rad :=
  (((ContinuousLinearMap.mul ℝ (U →L[ℝ] U)).flip (adjoint A.val)).comp
    ((ContinuousLinearMap.mul ℝ (U →L[ℝ] U)) A.val)).restrict (fun _ h ↦ D.congr_mem A.prop h)

theorem left_val (A X : D.levi) : (D.left A X).val = A.val*X.val := rfl

theorem right_val (A X : D.levi) : (D.right A X).val = X.val*A.val := rfl

theorem change_val (A : D.levi) (Y : D.rad) :
    (D.change A Y).val = A.val*Y.val*adjoint A.val := rfl

theorem balance (A : D.levi) : (D.right A).det = (D.left A).det :=
  balanced D.levi D.stable A.val _ _ (D.left_val A) (D.right_val A)

end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
