import CombUnipotent.Analysis.StarGenerationPhase

/-! # Recovering a weighted coefficient norm by scalar integration -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Decay
open MeasureTheory Filter Topology QuotientDual

variable {G : Type*} [MeasurableSpace G] {dg : Measure G}

theorem fatou_nonneg {f : ℕ → G → ℝ} {a : G → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hn : ∀ n g, 0 ≤ f n g) (hi : ∀ n, Integrable (f n) dg)
    (hm : ∀ n, Measurable (f n)) (hb : ∀ n, (∫ g, f n g ∂dg) ≤ t)
    (ha : Measurable a) (h : ∀ g, ∀ᶠ n in atTop, f n g = a g) :
    Integrable a dg ∧ (∫ g, a g ∂dg) ≤ t := by
  have hn' : 0 ≤ᵐ[dg] a := by
    refine ae_of_all _ fun g ↦ ?_
    obtain ⟨j,hj⟩ := (h g).exists
    exact hj ▸ hn j g
  have he (g : G) :
      liminf (fun n ↦ ENNReal.ofReal (f n g)) atTop = ENNReal.ofReal (a g) :=
    (tendsto_const_nhds.congr' ((h g).mono fun _ e ↦ congrArg ENNReal.ofReal e.symm)).liminf_eq
  have h₀ : ∫⁻ g, ENNReal.ofReal (a g) ∂dg ≤ ENNReal.ofReal t := by
    have hL := lintegral_liminf_le (μ := dg) (u := atTop)
      (f := fun n g ↦ ENNReal.ofReal (f n g)) (fun n ↦ (hm n).ennreal_ofReal)
    simp only [he] at hL
    apply hL.trans
    refine liminf_le_of_frequently_le ?_
    refine (Eventually.of_forall fun n ↦ ?_).frequently
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (hn n))]
    exact ENNReal.ofReal_le_ofReal (hb n)
  refine ⟨⟨ha.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn').mpr
    (h₀.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn' ha.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h₀).trans (ENNReal.toReal_ofReal ht).le

variable [TopologicalSpace G] [OpensMeasurableSpace G]
  {w : G → ℝ} (W : Weight dg w)

theorem Weight.polar (n : ℕ) {a : G → ℂ} (ha : Continuous a)
    {t : ℝ} (ht : 0 ≤ t) (h : ∀ f ∈ Rapid dg w, (∀ g, ‖f g‖ ≤ W.size n g) →
      Integrable (fun g ↦ f g * a g) dg ∧ (∫ g, f g * a g ∂dg).re ≤ t) :
    Integrable (fun g ↦ W.size n g * ‖a g‖) dg ∧ (∫ g, W.size n g * ‖a g‖ ∂dg) ≤ t := by
  have hf (j) := h _ (W.test_rapid n j ha) (W.test_le n j a)
  refine fatou_nonneg ht (W.test_nonneg n · a) (fun j ↦ (hf j).1.re)
    (fun j ↦ ((W.test_cont n j ha).mul ha).re.measurable) ?_
    ((W.continuous_size n).mul ha.norm).measurable (W.eventual n a)
  intro j
  exact (integral_re (hf j).1).trans_le (hf j).2

end BMSZ.Analysis.StarExact.Decay
