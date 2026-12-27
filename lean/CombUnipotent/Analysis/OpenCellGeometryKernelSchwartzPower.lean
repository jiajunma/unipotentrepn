import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzVolume

/-! # Haar integrability of an inverse power for a proper matrix height -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel MeasureTheory Filter Topology Metric
open scoped Classical

namespace Packing
variable {S T : Type*} [Group S] [NormedAddCommGroup T]
  {F : S → T}

variable [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
  [MeasurableMul S] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  [MeasurableSpace T] [BorelSpace T] (μ : Measure S)
  [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] [SFinite μ]
  (ν : Measure T) [ν.IsAddHaarMeasure]


omit [Group S] [MeasurableMul S] [OpensMeasurableSpace S] [TopologicalSpace S] [MeasurableSpace S] in
theorem tube_lower (k : ℕ) (s : S) (h : Integrable (fun x ↦ tube F k (s,x)) ν) :
    ν.real (ball (0:T) 1) * ((2 * wt (F s)) ^ (Module.finrank ℝ T + k))⁻¹ ≤
    ∫ x, tube F k (s,x) ∂ν := by
  let D := closedBall (F s) (2 * wt (F s))⁻¹
  let b := ((2 * wt (F s)) ^ k)⁻¹
  have hp := wt_pos (F s)
  have hd : MeasurableSet D := measurableSet_closedBall
  have hi : Integrable (D.indicator (fun _ ↦ b)) ν :=
    (integrable_indicator_iff hd).mpr
      (integrableOn_const (C := b) (isCompact_closedBall ..).measure_ne_top)
  have he : (∫ x, D.indicator (fun _ ↦ b) x ∂ν) ≤ ∫ x, tube F k (s,x) ∂ν := by
    apply integral_mono hi h
    intro x
    by_cases hx : x ∈ D
    · obtain ⟨hs,hb⟩ := small (F := F) (s := s) hx
      rw [Set.indicator_of_mem hx]
      simp only [tube,Set.indicator_of_mem hs]
      exact inv_anti₀ (pow_pos (wt_pos _) _) (pow_le_pow_left₀ (wt_pos _).le hb k)
    rw [Set.indicator_of_notMem hx]
    exact Set.indicator_nonneg (fun _ _ ↦
      inv_nonneg.mpr (pow_nonneg (wt_pos x).le k)) _
  rw [integral_indicator hd,setIntegral_const,smul_eq_mul,measureReal_def,
    show D = closedBall (F s) (2 * wt (F s))⁻¹ from rfl,ν.addHaar_closedBall _ (by positivity),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at he
  unfold b at he
  rw [measureReal_def,pow_add,mul_inv]
  rw [inv_pow] at he
  linarith

theorem inverse_power (hp : IsProperMap F) (hr : Relative F) :
    ∃ k : ℕ, Integrable (fun s ↦ (wt (F s) ^ k)⁻¹) μ := by
  let ν := (Measure.addHaar : Measure T)
  have hi := tube_integrable μ ν hp hr
  let d := Module.finrank ℝ T + ν.integrablePower
  let a := ν.real (ball (0:T) 1)
  have ha : 0 < a :=
    ENNReal.toReal_pos (measure_ball_pos ν _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨d,?_⟩
  apply (hi.integral_prod_left.const_mul ((2:ℝ)^d/a)).mono'
    (by unfold wt; exact (measurable_const.add hp.continuous.measurable.norm
      |>.pow_const d).inv.aestronglyMeasurable)
  filter_upwards [(integrable_prod_iff hi.aestronglyMeasurable).mp hi |>.1] with s hs
  have he : a * ((2 * wt (F s)) ^ d)⁻¹ ≤ _ := tube_lower ν _ s hs
  rw [mul_pow,mul_inv] at he
  have hw := wt_pos (F s)
  rw [Real.norm_of_nonneg (by positivity)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he
    (show 0 ≤ (2:ℝ)^d/a by positivity))
  field_simp

end Packing
end BMSZ.Analysis.OpenCell.Induction
