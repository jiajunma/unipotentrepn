import CombUnipotent.Theory.GoodIntegralOscillatorCWPrincipal

/-! # Dilation parameters of a compact determinant character -/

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


open ClassicalSpace
open Analysis.SectionTen.Moment
open Complex (I)
open Module SiegelSeed SiegelCircle

namespace Circle

open Real (exp)

def phase (z : ℂ) (t : ℝ) : ℂ := exp (-t) * (z.re : ℂ) + exp t * (z.im : ℂ) * I

variable {z : ℂ} (hz : conj z * z = 1) (t : ℝ)

theorem re_phase : (phase z t).re = exp (-t) * z.re := by simp [phase,-Complex.ofReal_exp]

theorem im_phase : (phase z t).im = exp t * z.im := by simp [phase,-Complex.ofReal_exp]

theorem conj_phase : conj (phase z t) = phase (conj z) t := by
  simp [phase,-Complex.ofReal_exp]

include hz in
theorem phase_ne : phase z t ≠ 0 := by
  intro he
  have hw : z = 0 := by
    apply Complex.ext
    · have ha := congrArg Complex.re he
      rw [re_phase,Complex.zero_re] at ha
      exact (mul_eq_zero.mp ha).resolve_left (Real.exp_ne_zero _)
    have ha := congrArg Complex.im he
    rw [im_phase,Complex.zero_im] at ha
    exact (mul_eq_zero.mp ha).resolve_left (Real.exp_ne_zero _)
  simp [hw] at hz

def turn (z : ℂ) (t : ℝ) := phase z t / (‖phase z t‖ : ℂ)

include hz in
theorem unit : conj (turn z t) * turn z t = 1 := by
  have hn := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (phase_ne hz t))
  rw [turn,map_div₀,Complex.conj_ofReal,div_mul_div_comm,Complex.conj_mul',← sq]
  exact div_self (pow_ne_zero _ hn)

include hz in
theorem square : turn z t ^ 2 = phase z t / phase (conj z) t := by
  rw [turn,div_pow,← Complex.conj_mul',← conj_phase]
  field_simp [phase_ne hz t]

theorem re_turn : (turn z t).re = exp (-t) * z.re / ‖phase z t‖ := by
  rw [turn,Complex.div_ofReal_re,re_phase]

theorem im_turn : (turn z t).im = exp t * z.im / ‖phase z t‖ := by
  rw [turn,Complex.div_ofReal_im,im_phase]

end Circle
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
