import CombUnipotent.Analysis.OpenCellCompactScaleBlocks

/-! # The coordinate orbit of block forms as a two-sided measure chart -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
namespace ParabolicScale
open MeasureTheory.Measure
variable {P E N : Type*} [Group P] [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
namespace Blocks
variable [MeasurableSpace P] [BorelSpace P]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]
  (D : Blocks P E N) (dx : Measure E) [dx.IsAddHaarMeasure] (dy : Measure N) [dy.IsAddHaarMeasure]

def chart :
    Chart ((dx.prod dy).restrict (Set.range D.q)) D.leftFactor
      (fun p ↦ (factor (D.L p) : ℝ≥0∞)) where
  q := D.q
  left := D.left
  right := D.right
  sample := D.cont.measurable
  joint := D.continuous_left.measurable
  mc := ((factor_cont D.L D.l_cont).mul (factor_cont D.C D.c_cont)).measurable
  mr p := (D.continuous_right p).measurable
  full := ae_restrict_mem D.open_range.measurableSet
  left_eq := D.l_mul
  right_eq := D.r_mul
  left_scale p f hf := pair_restrict dx dy D.q D.open_range.measurableSet
    (D.L p) (D.C p) (det_ne D.L p) (det_ne D.C p) _ measurable_const
    (fun u ↦ p*u) (fun u ↦ ⟨p⁻¹*u,mul_inv_cancel_left p u⟩) (D.l_mul p) f hf
  right_scale p f hf := by
    have h₁ : (D.R p).det ≠ 0 := (D.balanced p).symm ▸ det_ne D.L p
    have h₂ : (1 : N →L[ℝ] N).det ≠ 0 := by
      change (LinearMap.id (R := ℝ) (M := N)).det ≠ 0
      rw [LinearMap.det_id]
      exact one_ne_zero
    have h := pair_restrict dx dy D.q D.open_range.measurableSet
      (D.R p) 1 h₁ h₂ _ (D.act_cont _).measurable
      (fun u ↦ u*p) (fun u ↦ ⟨u*p⁻¹,inv_mul_cancel_right u p⟩) (D.r_mul p) f hf
    rw [factor_one,mul_one,show factor (D.R p) = factor (D.L p) by
      unfold factor; rw [D.balanced]] at h
    exact h

end Blocks
end ParabolicScale
end Compact
end BMSZ.Analysis.OpenCell
