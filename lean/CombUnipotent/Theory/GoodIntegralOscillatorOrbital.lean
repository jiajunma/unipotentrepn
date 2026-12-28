import CombUnipotent.Theory.GoodIntegralOscillatorHaar

/-! # A normalized orbit integral for the Schrödinger pairing -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace Orbital
variable {G X : Type} [Group G] [MeasurableSpace G] [MeasurableSpace X]
  {dg : Measure G} {dx : Measure X} {f : G → X → ℂ}

/-- The average of the phase, weighted by the absolute value.
The quotient is zero when the mass is zero. -/
def phase (dg : Measure G) (f : G → X → ℂ) (x : X) :=
  (∫ g, f g x ∂dg) / ((∫ g, ‖f g x‖ ∂dg : ℝ) : ℂ)

omit [Group G] [MeasurableSpace X] in
theorem normalized (x : X) :
    phase dg f x * ((∫ g, ‖f g x‖ ∂dg : ℝ) : ℂ) = ∫ g, f g x ∂dg := by
  unfold phase
  by_cases h : (∫ g, ‖f g x‖ ∂dg) = 0
  · have he := norm_integral_le_integral_norm (μ := dg) (fun g ↦ f g x)
    rw [h] at he
    rw [h,Complex.ofReal_zero,mul_zero,(norm_le_zero_iff.mp he)]
  exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr h)

omit [Group G] [MeasurableSpace X] in
theorem bounded (x : X) : ‖phase dg f x‖ ≤ 1 := by
  have he := norm_integral_le_integral_norm (μ := dg) (fun g ↦ f g x)
  have ha := (norm_nonneg _).trans he
  rw [phase,norm_div,Complex.norm_of_nonneg ha]
  exact div_le_one_of_le₀ he ha

omit [Group G] in
theorem measurable [SFinite dg] (h : Measurable (Function.uncurry f)) :
    Measurable (phase dg f) := by
  have hm : Measurable (Function.uncurry (fun g x ↦ ‖f g x‖)) := h.norm
  exact h.stronglyMeasurable.integral_prod_left.measurable.div
    (Complex.measurable_ofReal.comp hm.stronglyMeasurable.integral_prod_left.measurable)

/-- Only covariance of a single vector is necessary. -/
structure Motion (dx : Measure X) (f : G → X → ℂ) where
  p : G → X → X
  preserves : ∀ g (u : X → ℂ), (∫ x, u (p g x) ∂dx) = ∫ x, u x ∂dx
  translate : ∀ g t x, f t (p g x) = f (g*t) x
  jointly : Measurable (Function.uncurry f)

omit [MeasurableSpace X] in
theorem phase_eq [MeasurableMul G] [dg.IsMulLeftInvariant]
    (g : G) (x y : X) (h : ∀ t, f t y = f (g*t) x) :
    phase dg f y = phase dg f x := by
  simp_rw [phase,h]
  rw [integral_mul_left_eq_self (fun t ↦ f t x) g,
    integral_mul_left_eq_self (fun t ↦ ‖f t x‖) g]

end Orbital
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
