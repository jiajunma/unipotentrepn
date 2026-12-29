import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Flux and integration over a rotation period -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo
open MeasureTheory Set Filter Topology
open scoped Real InnerProductSpace

theorem flux_derivative (f : ℝ → ℂ) (v : ℂ) (x : ℝ) (h : HasDerivAt f v x) :
    HasDerivAt (fun t ↦ -(Real.sin t ^ 2) * ‖f t‖ ^ 2) (-2 * Real.sin x * Real.cos x * ‖f x‖ ^ 2 - Real.sin x ^ 2 * (2 * inner ℝ (f x) v)) x := by
  convert (((Real.hasDerivAt_sin x).pow 2).neg.mul h.norm_sq) using 1 <;>
    simp [real_inner_comm v (f x)] <;> ring

theorem flux_integral (f : ℝ → ℂ) (d : ℝ → ℝ) (hc : Continuous d)
    (hd : ∀ x, HasDerivAt (fun t ↦ -(Real.sin t ^ 2) * ‖f t‖ ^ 2) (d x) x) :
    (∫ t in (0 : ℝ)..2 * π, d t) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    (hc.intervalIntegrable _ _)]
  simp [Real.sin_two_pi]

theorem differentiation_on_period (f d : ℝ → ℝ → ℝ) (s T C : ℝ) (hT : 0 < T)
    (hf : ∀ r, Continuous (f r)) (hd : Continuous (d s))
    (hb : ∀ r ∈ Icc (s - 1) (s + 1), ∀ t ∈ Icc 0 T, ‖d r t‖ ≤ C)
    (hdf : ∀ r t, HasDerivAt (fun x ↦ f x t) (d r t) r) :
    HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..T, f x t) (∫ t in (0 : ℝ)..T, d s t) s := by
  simp only [intervalIntegral.integral_of_le hT.le]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc 0 T)) (F := f) (F' := d)
    (bound := fun _ ↦ C) (s := Icc (s - 1) (s + 1))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Icc_mem_nhds (by linarith) (by linarith)
  · exact Filter.Eventually.of_forall fun r ↦ (hf r).aestronglyMeasurable
  · exact (hf s).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · exact hd.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact fun r hr ↦ hb r hr t (Ioc_subset_Icc_self ht)
  · exact integrable_const C
  · exact Filter.Eventually.of_forall fun t r _ ↦ hdf r t

theorem circle_integral (T : ℝ) [Fact (0 < T)] (f : AddCircle T → ℝ) :
    (∫ t, f t) = ∫ t in (0 : ℝ)..T, f (t : AddCircle T) := by
  simpa only [zero_add] using (AddCircle.intervalIntegral_preimage T 0 f).symm

end BMSZ.Theory.Paper.JAMS.RankTwo
