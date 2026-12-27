import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzBall

/-! # Integrating a shrinking tube over the ambient vector space -/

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


theorem integrable_power :
    Integrable (fun x : T ↦ (wt x ^ ν.integrablePower)⁻¹) ν := by
  have h := Measure.integrable_pow_neg_integrablePower ν
  have he (x : T) : (1 + ‖x‖) ^ (-(ν.integrablePower : ℝ)) =
      (wt x ^ ν.integrablePower)⁻¹ := by
    rw [Real.rpow_neg (by positivity),Real.rpow_natCast]
    rfl
  simp_rw [he] at h
  exact h

def tube (F : S → T) (k : ℕ) (z : S × T) : ℝ :=
  (near F z.2).indicator (fun _ ↦ (wt z.2 ^ k)⁻¹) z.1

omit [Group S] [MeasurableMul S] in
theorem tube_measurable (hf : Continuous F) (k : ℕ) :
    StronglyMeasurable (tube F k) := by
  let D := {z : S × T | dist (F z.1) z.2 ≤ (wt z.2)⁻¹}
  have hm : MeasurableSet D :=
    measurableSet_le ((hf.measurable.comp measurable_fst).dist measurable_snd)
      (measurable_const.add measurable_snd.norm).inv
  exact ((measurable_const.add measurable_snd.norm).pow_const k).inv.stronglyMeasurable.indicator hm

theorem tube_integrable (hp : IsProperMap F) (hr : Relative F) :
    Integrable (tube F ν.integrablePower) (μ.prod ν) := by
  obtain ⟨C,hC⟩ := measure_near μ hp hr
  have hm (x) : MeasurableSet (near F x) :=
    measurableSet_le (hp.continuous.measurable.dist measurable_const) measurable_const
  have ht := tube_measurable hp.continuous ν.integrablePower
  apply (integrable_prod_iff' ht.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun x ↦ ?_,?_⟩
  · exact (integrable_indicator_iff (hm x)).mpr (integrableOn_const (C := (wt x ^ ν.integrablePower)⁻¹) (hC x).1)
  apply ((integrable_power ν).const_mul C).mono'
    ht.norm.integral_prod_left'.aestronglyMeasurable
  filter_upwards with x
  have h : ∀ s : S, ‖tube F ν.integrablePower (s,x)‖ =
      (near F x).indicator (fun _ ↦ (wt x ^ ν.integrablePower)⁻¹) s := by
    intro s
    have pos := wt_pos x
    by_cases hs : s ∈ near F x
    · simp [tube,hs,abs_of_pos pos]
    · simp [tube,hs]
  simp_rw [h]
  have pos := wt_pos x
  rw [integral_indicator (hm x),setIntegral_const,smul_eq_mul,
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (hC x).2 (by positivity)

end Packing
end BMSZ.Analysis.OpenCell.Induction
