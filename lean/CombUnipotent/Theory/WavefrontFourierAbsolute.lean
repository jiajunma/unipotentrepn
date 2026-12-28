import CombUnipotent.Theory.WavefrontFourierTransform

/-! # Joint integrability from two weighted bounds -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ContDiff SchwartzMap FourierTransform RealInnerProductSpace

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace P]
    {μ : Measure P} {f : P → E → ℂ}

theorem weight_majorant {x b c u : ℝ} (d : ℕ)
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hb : u ≤ b) (hc : x^d*u ≤ c) :
    u ≤ ((1+x)^d)⁻¹ * (2^d*(b+c)) := by
  rw [mul_comm,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  rcases le_total x 1 with h|h
  · have hr : 1 + x ≤ 2 := by linarith
    have hz : 0 ≤ c := (mul_nonneg (pow_nonneg hx d) hu).trans hc
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hr d) (hb.trans (le_add_of_nonneg_right hz))
      hu (by positivity)
  have hr : 1 + x ≤ 2*x := by linarith
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr d) hu).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc.trans (le_add_of_nonneg_left (hu.trans hb))) (by positivity)

theorem UniformFamily.joint [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (h : UniformFamily μ f) (η : Measure E) [η.IsAddHaarMeasure]
    (hf : AEStronglyMeasurable (fun t : E × P ↦ f t.2 t.1) (η.prod μ)) :
    Integrable (fun t : E × P ↦ f t.2 t.1) (η.prod μ) := by
  let d := finrank ℝ E + 1
  obtain ⟨b,hb,he⟩ := h.bound 0
  obtain ⟨c,hc,hh⟩ := h.decay d 0
  have hi := (norm_weight_integrable η).mul_prod ((hb.add hc).const_mul (2^d))
  refine hi.mono' hf (Eventually.of_forall fun t ↦ ?_)
  have h₁ := he t.1 t.2
  have h₂ := hh t.1 t.2
  simp only [jet,norm_iteratedFDeriv_zero] at h₁ h₂
  exact weight_majorant d (norm_nonneg t.1) (norm_nonneg _) h₁ h₂

end BMSZ.Theory.WavefrontRow.Incidence.Germs
