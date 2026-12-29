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

theorem rotation_integral (T : ℝ) (f : ℝ → ℝ) (h : Function.Periodic f T) (s : ℝ) :
    (∫ t in (0 : ℝ)..T, f (t + s)) = ∫ t in (0 : ℝ)..T, f t := by
  rw [intervalIntegral.integral_comp_add_right f s]
  simpa [zero_add, add_comm] using h.intervalIntegral_add_eq s 0

theorem rectangle_bound (d : ℝ → ℝ → ℝ) (hd : Continuous (Function.uncurry d)) (s T : ℝ) :
    ∃ C : ℝ, ∀ r ∈ Icc (s - 1) (s + 1), ∀ t ∈ Icc 0 T, ‖d r t‖ ≤ C := by
  have hK : IsCompact (Icc (s - 1) (s + 1) ×ˢ Icc (0 : ℝ) T) :=
    isCompact_Icc.prod isCompact_Icc
  have hf : ContinuousOn (fun p : ℝ × ℝ => ‖d p.1 p.2‖)
      (Icc (s - 1) (s + 1) ×ˢ Icc (0 : ℝ) T) :=
    hd.norm.continuousOn
  obtain ⟨C, hC⟩ := hK.bddAbove_image hf
  refine ⟨C, fun r hr t ht => ?_⟩
  have hmem : (r, t) ∈ Icc (s - 1) (s + 1) ×ˢ Icc (0 : ℝ) T := ⟨hr, ht⟩
  exact hC (mem_image_of_mem (fun p : ℝ × ℝ => ‖d p.1 p.2‖) hmem)

theorem pairing_from_norm {V E : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (A B : V →ₗ[ℂ] E) (h : ∀ v, ‖A v‖ = ‖B v‖) (v w : V) :
    inner ℂ (A v) (A w) = inner ℂ (B v) (B w) := by
  have hadd : ‖A v + A w‖ = ‖B v + B w‖ := by
    simpa only [map_add] using h (v + w)
  have hsub : ‖A v - A w‖ = ‖B v - B w‖ := by
    simpa only [map_sub] using h (v - w)
  have Hplus (c : ℂ) :
      ‖A v + c • A w‖ = ‖B v + c • B w‖ := by
    simpa only [map_add, map_smul] using h (v + c • w)
  have Hminus (c : ℂ) :
      ‖A v - c • A w‖ = ‖B v - c • B w‖ := by
    simpa only [map_sub, map_smul] using h (v - c • w)
  simp only [inner_eq_sum_norm_sq_div_four, hadd, hsub, Hplus, Hminus] <;> ring

end BMSZ.Theory.Paper.JAMS.RankTwo
