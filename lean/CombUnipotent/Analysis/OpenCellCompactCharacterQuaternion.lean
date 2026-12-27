import CombUnipotent.Analysis.OpenCellCompactCharacterProjection

/-! # Averaging over the complex structure and a real or quaternionic structure -/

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
open InnerProductSpace

structure Conjugation (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U] where
  i : (U →L[ℝ] U)
  j : (U →L[ℝ] U)
  sign : ℝ
  cases : sign = 1 ∨ sign = -1
  ii : ∀ x, i (i x) = -x
  jj : ∀ x, j (j x) = sign • x
  ji : ∀ x, j (i x) = -i (j x)

namespace Conjugation
variable (Q : Conjugation U)

def project (X : (U →L[ℝ] U)) : (U →L[ℝ] U) :=
  X - Q.i*X*Q.i + Q.sign • (Q.j*X*Q.j) - Q.sign • (Q.i*Q.j*X*Q.j*Q.i)

omit [FiniteDimensional ℝ U] in
theorem project_apply (X : (U →L[ℝ] U)) (v : U) :
    Q.project X v = X v - Q.i (X (Q.i v)) + Q.sign • Q.j (X (Q.j v)) -
      Q.sign • Q.i (Q.j (X (Q.j (Q.i v)))) := rfl

omit [FiniteDimensional ℝ U] in
theorem project_i (X : (U →L[ℝ] U)) : Q.project X * Q.i = Q.i * Q.project X := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [mul_def,comp_apply,project_apply,map_add,map_sub,map_neg,Q.ji,Q.ii,neg_neg,map_smul]
  module

omit [FiniteDimensional ℝ U] in
theorem project_j (X : (U →L[ℝ] U)) : Q.project X * Q.j = Q.j * Q.project X := by
  apply ContinuousLinearMap.ext
  intro x
  rcases Q.cases with h|h <;>
    simp only [mul_def,comp_apply,project_apply,map_add,map_sub,map_neg,Q.ji,Q.jj,neg_neg,
      h,one_smul,neg_smul] <;> abel

omit [FiniteDimensional ℝ U] in
theorem project_left {Z : (U →L[ℝ] U)} (hi : Z*Q.i = Q.i*Z) (hj : Z*Q.j = Q.j*Z) (X : (U →L[ℝ] U)) :
    Q.project (Z*X) = Z*Q.project X := by
  have hi' (v) : Q.i (Z v) = Z (Q.i v) := DFunLike.congr_fun hi.symm v
  have hj' (v) : Q.j (Z v) = Z (Q.j v) := DFunLike.congr_fun hj.symm v
  apply ContinuousLinearMap.ext
  intro x
  simp only [project_apply,mul_def,comp_apply,map_add,map_sub,map_smul,hi',hj']

end Conjugation
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
