import CombUnipotent.Theory.GoodIntegralOscillatorCirclePhase

/-! # The real derivative of each compact determinant power -/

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

theorem phase_zero (z : ℂ) : phase z 0 = z := by
  simp only [phase,neg_zero,Real.exp_zero,Complex.ofReal_one,one_mul,Complex.re_add_im]

theorem phase_diff (z : ℂ) : HasDerivAt (phase z) (-conj z) 0 := by
  have h₁ : HasDerivAt (fun t : ℝ ↦ (exp (-t) : ℂ)) (-1) 0 := by
    simpa only [Pi.neg_apply,id_eq,neg_zero,Real.exp_zero,one_mul,Complex.ofReal_neg,
      Complex.ofReal_one] using ((hasDerivAt_id' (0:ℝ)).neg.exp.ofReal_comp)
  have h₂ : HasDerivAt (fun t : ℝ ↦ (exp t : ℂ)) 1 0 := by
    simpa only [Real.exp_zero,Complex.ofReal_one] using (Real.hasDerivAt_exp (0:ℝ)).ofReal_comp
  have h := (h₁.mul_const (z.re : ℂ)).add ((h₂.mul_const (z.im : ℂ)).mul_const I)
  have e : -1 * (z.re : ℂ) + 1 * (z.im : ℂ) * I = -conj z := by
    have hz := Complex.re_add_im (conj z)
    rw [Complex.conj_re,Complex.conj_im,Complex.ofReal_neg] at hz
    rw [← hz]
    ring
  rw [e] at h
  exact h

def value (z : ℂ) (n : ℤ) (t : ℝ) :=
  (phase z t / phase (conj z) t) ^ n / (phase z t * phase (conj z) t)

theorem diff_aux (z : ℂ) (hz : conj z * z = 1) (n : ℤ) :
    HasDerivAt (value z n)
      (((n:ℂ) + 1) * (z ^ 2) ^ (n+1) + (1 - n) * (z ^ 2) ^ (n-1)) 0 := by
  have hc : conj z ≠ 0 := left_ne_zero_of_mul_eq_one hz
  have hn : z ≠ 0 := right_ne_zero_of_mul_eq_one hz
  have hq := (phase_diff z).div (phase_diff (conj z)) (by rwa [phase_zero])
  have hp := (hasDerivAt_zpow n _ (Or.inl (show (phase z / phase (conj z)) 0 ≠ 0 by
    rw [Pi.div_apply,phase_zero,phase_zero]
    exact div_ne_zero hn hc))).comp 0 hq
  have h := hp.div ((phase_diff z).mul (phase_diff (conj z))) (by
    rw [Pi.mul_apply,phase_zero,phase_zero]
    exact mul_ne_zero hn hc)
  simp only [Function.comp_apply,Pi.div_apply,Pi.mul_apply,phase_zero,starRingEnd_self_apply] at h
  convert h using 1 <;> try rfl
  have hw : conj z = z⁻¹ := eq_inv_of_mul_eq_one_left hz
  rw [hw,div_inv_eq_mul,← sq,zpow_sub₀ (pow_ne_zero _ hn),zpow_add₀ (pow_ne_zero _ hn)]
  simp only [zpow_one]
  field_simp
  ring

end Circle
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
