import CombUnipotent.Theory.GoodIntegralOscillatorCircleRallis

/-! # The two radial Fourier coefficients at a determinant line -/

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

namespace Quat

open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open Family.SiegelFactors
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large

open Rallis.Circle

def radial (z : ℂ) (r : ℕ) (m : ℤ) (t : ℝ) :=
  (phase z t / phase (conj z) t) ^ ((r:ℤ) * m) / (phase z t * phase (conj z) t) ^ (r*r)

theorem radial_diff (z : ℂ) (hz : conj z * z = 1) (r : ℕ) (m : ℤ) :
    HasDerivAt (radial z r m)
      ((r:ℂ) * (m + (r:ℂ)) * (z ^ 2) ^ ((r:ℤ) * m + 1) +
        (r:ℂ) * (r - (m:ℂ)) * (z ^ 2) ^ ((r:ℤ) * m - 1)) 0 := by
  have hc : conj z ≠ 0 := left_ne_zero_of_mul_eq_one hz
  have hn : z ≠ 0 := right_ne_zero_of_mul_eq_one hz
  have hq := (phase_diff z).div (phase_diff (conj z)) (by rwa [phase_zero])
  have hp := (hasDerivAt_zpow ((r:ℤ) * m) _ (Or.inl
    (show (Circle.phase z / Circle.phase (conj z)) 0 ≠ 0 by
      rw [Pi.div_apply,phase_zero,phase_zero]
      exact div_ne_zero hn hc))).comp 0 hq
  have h := hp.div (((phase_diff z).mul (phase_diff (conj z))).pow (r*r)) (by
    simp [phase_zero,hn,hc])
  have hz' := (mul_comm z (conj z)).trans hz
  simp only [Function.comp_apply,Pi.div_apply,Pi.mul_apply,phase_zero,starRingEnd_self_apply,
    Pi.pow_apply,hz',one_pow,mul_one,div_one,Int.cast_mul,Int.cast_natCast,Nat.cast_mul] at h
  convert h using 1 <;> try rfl
  have hw : conj z = z⁻¹ := eq_inv_of_mul_eq_one_left hz
  rw [hw,div_inv_eq_mul,← sq,zpow_sub₀ (pow_ne_zero _ hn),zpow_add₀ (pow_ne_zero _ hn)]
  simp only [zpow_one]
  field_simp
  ring

end Quat
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
