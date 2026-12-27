import CombUnipotent.Analysis.OpenCellCompactQuadraticInput

/-! # The sign of the complex determinant in (6.5) -/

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
open scoped ComplexConjugate
variable {D} {V : Type*} [AddCommGroup V] [Module ℂ V]

namespace Paper
variable (E : D.Paper V) (A : D.levi)

theorem J_onto : Function.Surjective E.J := by
  intro v
  rcases E.sign with h | h
  · exact ⟨E.J v,by rw [E.square,h,one_smul]⟩
  · exact ⟨-E.J v,by rw [map_neg,E.square,h,neg_one_smul,neg_neg]⟩

theorem commute_real (v : V) :
    E.complexBlock A (E.J v) = E.J (E.complexBlock A v) := by
  have h := DFunLike.congr_fun ((E.commutant _).mp A.prop).2 (E.e v)
  rw [mul_def,mul_def,comp_apply,comp_apply,conjugationJ_apply] at h
  apply E.e.injective
  rw [E.block_apply,E.e.apply_symm_apply,h,← conjugationJ_apply,E.block_apply,
    E.e.apply_symm_apply]

theorem real_square : (E.complexBlock A).det ^ 2 = (A.val.det : ℂ) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_injective E.e.toLinearMap E.e.injective
  have : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  have hh := det_fixed E.J (E.complexBlock A) E.J_onto (E.commute_real A)
  have hr : A.val.det = ‖(E.complexBlock A).det‖^2 :=
    real_det_eq E.e _ ((E.commutant _).mp A.prop).1
  rw [sq,hr,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,hh]

theorem det_sign (h : |A.val.det| = 1) :
    (E.complexBlock A).det = 1 ∨ (E.complexBlock A).det = -1 := by
  have hr : A.val.det = ‖(E.complexBlock A).det‖^2 :=
    real_det_eq E.e _ ((E.commutant _).mp A.prop).1
  rw [abs_of_nonneg (hr.symm ▸ sq_nonneg _)] at h
  apply sq_eq_one_iff.mp
  rw [E.real_square,h,Complex.ofReal_one]
end Paper

end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
