import CombUnipotent.Theory.GoodIntegralOscillatorSmallDNorm

/-! # The two adjacent infinitesimal coefficients in a linear Siegel series -/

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

open OscillatorChoice.Rallis.Circle (phase_zero phase_diff turn)

def value (z : ℂ) (m : ℤ) (t : ℝ) := (radial z t)⁻¹ * turn z t ^ m

theorem diff {z : ℂ} (hz : ‖z‖ = 1) (m : ℤ) :
    HasDerivAt (value z m)
      ((((m:ℂ)+1)/2) * z ^ (m+2) + ((1-m)/2) * z ^ (m-2)) 0 := by
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have h0 := (at_zero hz).trans_ne one_ne_zero
  have ht := (Circle.phase_diff z).div (radial_diff hz) h0
  have he : (Circle.phase z / radial z) 0 ≠ 0 := by
    rw [Pi.div_apply,phase_zero,at_zero hz,div_one]
    exact hn
  have hp := (hasDerivAt_zpow m _ (Or.inl he)).comp 0 ht
  have h := ((radial_diff hz).inv h0).mul hp
  simp only [Function.comp_apply,Pi.div_apply,Pi.inv_apply,phase_zero,at_zero hz,
    div_one,inv_one,one_pow] at h
  convert h using 1 <;> try rfl
  rw [← Complex.inv_eq_conj hz,zpow_add₀ hn,zpow_sub₀ hn,zpow_sub₀ hn,zpow_one]
  norm_num
  field_simp
  ring

end SmallD
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
