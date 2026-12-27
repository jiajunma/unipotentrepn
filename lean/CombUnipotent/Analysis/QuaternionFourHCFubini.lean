import CombUnipotent.Analysis.QuaternionFourHCRadial

/-! # Fubini in the coordinate chosen for quaternionic division -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QFour.Tube
open MeasureTheory Set
open QMat (H Column)
open scoped ENNReal

theorem iterate (f : Space → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : Space, f x) = ∫⁻ a : H, ∫⁻ c : H, ∫⁻ d : H, ∫⁻ b : H, f ((a,b),(c,d)) := by
  have h₁ := lintegral_prod (μ := (volume : Measure H).prod volume)
    (ν := (volume : Measure H).prod volume) f hf.aemeasurable
  refine h₁.trans ?_
  have h₂ : Measurable (fun u : Column ↦ ∫⁻ v : Column, f (u,v)) :=
    (show Measurable (Function.uncurry (fun u v ↦ f (u,v))) from hf).lintegral_prod_right
  refine (lintegral_prod (μ := volume) (ν := volume) _ h₂.aemeasurable).trans ?_
  refine lintegral_congr fun a ↦ ?_
  have h₃ : Measurable (fun p : H × Column ↦ f ((a,p.1),p.2)) :=
    hf.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have e := lintegral_lintegral_swap (μ := volume) (ν := volume)
    (f := fun b : H ↦ fun v : Column ↦ f ((a,b),v)) h₃.aemeasurable
  refine e.trans ?_
  have hm : Measurable (fun p : Column × H ↦ f ((a,p.2),p.1)) := h₃.comp measurable_swap
  exact lintegral_prod (μ := volume) (ν := volume) _ hm.lintegral_prod_right.aemeasurable

def cap (ε : ℝ) : Set Space :=
  tube ε ∩ {x | ‖x.2.1‖ ≤ ‖x.1.1‖}

theorem cap_meas (ε : ℝ) : MeasurableSet (cap ε) :=
  (tube_compact ε).measurableSet.inter (measurableSet_le (by fun_prop) (by fun_prop))

def test (t ε : ℝ) : Space → ℝ≥0∞ :=
  (cap ε).indicator (fun x ↦ ENNReal.ofReal (kernel t x.swap))

theorem test_meas (t ε : ℝ) : Measurable (test t ε) :=
  (((kernel_cont t).comp continuous_swap).measurable.ennreal_ofReal).indicator (cap_meas ε)

theorem kernel_swap (t : ℝ) (x : Space) (h : ‖x.2.1‖ ≤ ‖x.1.1‖) :
    kernel t x ≤ kernel t x.swap := by
  rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩
  change ‖c‖ ≤ ‖a‖ at h
  have hp := WallHC.shift_pos t
  rw [kernel,kernel,Prod.swap_prod_mk,scalar_flip,inv_eq_one_div,inv_eq_one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h 2) le_rfl) _) (by positivity)

theorem flip_tube {x : Space} {ε : ℝ} (h : x ∈ tube ε) : x.swap ∈ tube ε := by
  rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩
  refine ⟨?_,?_⟩
  · exact (add_comm _ _).trans_le h.1
  · exact (congrArg dev (shift_flip c d a b)).trans_le h.2

theorem split_integral (t ε : ℝ) :
    (∫⁻ x in tube ε, ENNReal.ofReal (kernel t x)) ≤ 2 * ∫⁻ x, test t ε x := by
  have hm := test_meas t ε
  have he : MeasurePreserving Prod.swap (volume : Measure Space) volume :=
    Measure.measurePreserving_swap
  rw [two_mul,← he.lintegral_comp hm]
  rw [← lintegral_indicator (tube_compact ε).measurableSet]
  have he' := he.lintegral_comp hm
  conv_rhs => lhs; rw [he']
  rw [← lintegral_add_left hm]
  refine lintegral_mono fun x ↦ ?_
  by_cases hx : x ∈ tube ε
  · rw [indicator_of_mem hx]
    rcases le_total ‖x.2.1‖ ‖x.1.1‖ with h|h
    · have hc : x ∈ cap ε := ⟨hx,h⟩
      refine le_add_right ?_
      rw [test,indicator_of_mem hc]
      exact ENNReal.ofReal_le_ofReal (kernel_swap t x h)
    · have hc : x.swap ∈ cap ε := ⟨flip_tube hx,h⟩
      refine le_add_left ?_
      rw [test,indicator_of_mem hc,Prod.swap_swap]
  · rw [indicator_of_notMem hx]
    exact bot_le

end BMSZ.Analysis.Principal.Model.QFour.Tube
