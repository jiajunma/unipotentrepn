import CombUnipotent.Analysis.OpenCellCompactScaleLocal

/-! # Left and right changes of variables for block coordinates -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
namespace ParabolicScale
open MeasureTheory.Measure
variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]
  (dx : Measure E) [dx.IsAddHaarMeasure] (dy : Measure N) [dy.IsAddHaarMeasure]

def factor (A : E →L[ℝ] E) : ℝ≥0 := Real.nnabs (A.det)⁻¹

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem factor_mul (A B : E →L[ℝ] E) : factor (A*B) = factor A * factor B := by
  change Real.nnabs ((A.toLinearMap.comp B.toLinearMap).det)⁻¹ = _
  rw [LinearMap.det_comp,mul_inv,map_mul]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem factor_one : factor (1 : E →L[ℝ] E) = 1 := by
  change Real.nnabs (LinearMap.id (R := ℝ) (M := E)).det⁻¹ = _
  rw [LinearMap.det_id,inv_one,map_one]

theorem linear (A : E →L[ℝ] E) (ha : A.det ≠ 0) (f : E → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (A x) ∂dx) = (factor A : ℝ≥0∞) * ∫⁻ x, f x ∂dx := by
  have h : dx.map A = (factor A : ℝ≥0∞) • dx := by
    rw [show dx.map A = _ from map_linearMap_addHaar_eq_smul_addHaar dx (f := A.toLinearMap) ha]
    rw [ENNReal.ofReal_eq_coe_nnreal (abs_nonneg _)]
    rfl
  rw [← lintegral_map hf A.continuous.measurable,h,lintegral_smul_measure]
  rfl

theorem linear_pair (A : E →L[ℝ] E) (B : N →L[ℝ] N) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (w : E → N) (hw : Measurable w) (f : E × N → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f (A z.1, w z.1+B z.2) ∂dx.prod dy) =
      ((factor A * factor B : ℝ≥0) : ℝ≥0∞) * ∫⁻ z, f z ∂dx.prod dy := by
  have hm : Measurable (fun z : E × N ↦ f (A z.1, w z.1+B z.2)) :=
    hf.comp ((A.continuous.measurable.comp measurable_fst).prodMk
      ((hw.comp measurable_fst).add (B.continuous.measurable.comp measurable_snd)))
  rw [lintegral_prod _ hm.aemeasurable,lintegral_prod _ hf.aemeasurable]
  have he (x) : (∫⁻ y, f (A x,w x+B y) ∂dy) =
      (factor B : ℝ≥0∞) * ∫⁻ y, f (A x,y) ∂dy := by
    have hc := linear dy B hb (fun y ↦ f (A x,w x+y))
      (hf.comp (measurable_const.prodMk (measurable_const.add measurable_id)))
    rw [hc,lintegral_add_left_eq_self (fun y ↦ f (A x,y))]
  simp_rw [he]
  rw [lintegral_const_mul _ (show Measurable (fun x ↦ ∫⁻ y, f (A x,y) ∂dy) from
    (hf.lintegral_prod_right' (ν := dy)).comp A.continuous.measurable)]
  rw [linear dx A ha (fun x ↦ ∫⁻ y, f (x,y) ∂dy) hf.lintegral_prod_right',ENNReal.coe_mul]
  ac_rfl

end ParabolicScale
end Compact
end BMSZ.Analysis.OpenCell
