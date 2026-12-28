import CombUnipotent.Theory.GoodIntegralOscillatorCircleDiff

/-! # Derivative of the radial factor in the real symplectic plane -/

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

namespace SmallD

open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open Family.SiegelFactors
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large

open OscillatorChoice.Rallis.Circle (phase phase_zero phase_diff turn)

def radial (z : ℂ) (t : ℝ) : ℂ := ‖Circle.phase z t‖

variable {z : ℂ} (hz : ‖z‖ = 1)

include hz

theorem at_zero : radial z 0 = 1 := by
  rw [radial,phase_zero,hz,Complex.ofReal_one]

theorem radial_diff : HasDerivAt (radial z) (-(z ^ 2 + (conj z) ^ 2) / 2) 0 := by
  have hh : ∃ a : ℂ, HasDerivAt (radial z) a 0 := by
    have he : ‖Circle.phase z 0‖ ^ 2 ≠ 0 := by rw [phase_zero,hz]; norm_num
    have ht := ((phase_diff z).norm_sq.sqrt he).ofReal_comp
    simp only [Real.sqrt_sq (norm_nonneg _)] at ht
    exact ⟨_,ht⟩
  obtain ⟨a,ha⟩ := hh
  have e : radial z * radial z = Circle.phase z * Circle.phase (conj z) := by
    funext t
    rw [Pi.mul_apply,Pi.mul_apply,radial,← Circle.conj_phase,mul_comm (Circle.phase z t),
      Complex.conj_mul',sq]
  have h := ha.mul ha
  rw [e,at_zero hz] at h
  have hu := h.unique ((phase_diff z).mul (phase_diff (conj z)))
  simp only [phase_zero,starRingEnd_self_apply] at hu
  have hx : a = -(z ^ 2 + (conj z) ^ 2) / 2 := by linear_combination hu / 2
  rwa [← hx]

end SmallD
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
