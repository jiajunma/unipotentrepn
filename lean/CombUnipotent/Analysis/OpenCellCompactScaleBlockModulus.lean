import CombUnipotent.Analysis.OpenCellCompactScaleBlockChart

/-! # The modular character is the determinant on the vector radical -/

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
variable [MeasurableSpace P] [BorelSpace P] [IsTopologicalGroup P] [LocallyCompactSpace P]
  [SecondCountableTopology P] [T2Space P]
  (D : Blocks P E N)
  (dp : Measure P) [dp.IsHaarMeasure]

include dp in
theorem modular {U : Set (E × N)} (hu : IsCompact U) (hn : U ∈ 𝓝 (D.q 1))
    (hs : IsCompact (D.q ⁻¹' U)) (p : P) :
    modularCharacter p = Real.nnabs (D.C p).det := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace N := borel N
  have : BorelSpace N := ⟨rfl⟩
  let dx : Measure E := addHaar
  let dy : Measure N := addHaar
  have hp : 0 < ((dx.prod dy).restrict (Set.range D.q)) U := by
    rw [Measure.restrict_apply hu.measurableSet]
    exact (dx.prod dy).measure_pos_of_mem_nhds
      (inter_mem hn (D.open_range.mem_nhds (Set.mem_range_self _)))
  have he : factor (D.L p) = D.leftFactor p * modularCharacter p := by
    apply ENNReal.coe_injective
    rw [ENNReal.coe_mul]
    exact (D.chart dx dy).ratio_local dp D.cont hu hn hs hp p
  change factor (D.L p) = factor (D.L p) * factor (D.C p) * modularCharacter p at he
  have hl : factor (D.L p) ≠ 0 := by
    apply ne_of_gt
    change 0 < Real.nnabs (D.L p).det⁻¹
    exact_mod_cast (show (0:ℝ) < (Real.nnabs (D.L p).det⁻¹ : ℝ) from
      by rw [Real.coe_nnabs]; exact abs_pos.mpr (inv_ne_zero (det_ne D.L p)))
  have hr : factor (D.C p)*modularCharacter p = 1 :=
    mul_left_cancel₀ hl (by rw [← mul_assoc,← he,mul_one])
  rw [factor,map_inv₀] at hr
  have hne := left_ne_zero_of_mul_eq_one hr
  exact mul_left_cancel₀ hne (hr.trans (inv_mul_cancel₀ (fun h ↦ hne (by rw [h,inv_zero]))).symm)

end Blocks
end ParabolicScale
end Compact
end BMSZ.Analysis.OpenCell
