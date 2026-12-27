import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import CombUnipotent.Analysis.OpenCellCompactCharacterReal

/-! # The complex determinant in the normalization of (6.5) -/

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
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (e : V ≃ₗ[ℝ] U)
variable (A : (U →L[ℝ] U)) (h : A*complexI e = complexI e*A)

include h in
theorem commute_I (x : V) :
    e.symm (A (e (Complex.I • x))) = Complex.I • (e.symm (A (e x))) := by
  have he := DFunLike.congr_fun h (e x)
  rw [mul_def,mul_def,comp_apply,comp_apply,complexI_apply] at he
  apply e.injective
  rw [e.apply_symm_apply,he,← complexI_apply,e.apply_symm_apply]

def complexLinear : V →ₗ[ℂ] V where
  toFun x := e.symm (A (e x))
  map_add' x y := by simp
  map_smul' t x := by
    change e.symm (A (e (t • x))) = t • (e.symm (A (e x)))
    rw [← Complex.re_add_im t,add_smul,add_smul,mul_smul,mul_smul,
      Complex.coe_smul,Complex.coe_smul,Complex.coe_smul,Complex.coe_smul,
      map_add,map_smul,map_smul,map_add,map_smul,map_smul,map_add,map_smul,map_smul,
      commute_I e A h]

theorem real_det_eq :
    A.det = ‖(complexLinear e A h).det‖^2 := by
  let F := (complexLinear e A h).restrictScalars ℝ
  have hf : A.toLinearMap = e.toLinearMap.comp (F.comp e.symm.toLinearMap) := by
    apply LinearMap.ext
    intro y
    change A y = e (e.symm (A (e (e.symm y))))
    rw [e.apply_symm_apply,e.apply_symm_apply]
  change LinearMap.det A.toLinearMap = _
  rw [hf,LinearMap.det_conj]
  unfold F
  rw [LinearMap.det_restrictScalars,Algebra.norm_complex_apply,Complex.normSq_eq_norm_sq]

theorem complex_det_pow (ν : ℝ) :
    ‖(complexLinear e A h).det‖ ^ ν = |A.det| ^ (ν / 2) := by
  rw [real_det_eq e A h,abs_of_nonneg (sq_nonneg _),← Real.rpow_natCast_mul (norm_nonneg _)]
  norm_num
  rw [show (2:ℝ)*(ν/2) = ν by ring]

end Siegel
end Compact
end BMSZ.Analysis.OpenCell
