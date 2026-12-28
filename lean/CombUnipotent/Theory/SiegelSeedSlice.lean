import CombUnipotent.Theory.SiegelSeedCover

/-! # A continuous curve from every parabolic element to its Levi part -/

noncomputable section

namespace BMSZ.Theory.SiegelSeed
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Analysis.Symplectic Analysis.Heisenberg ClassicalSpace Analysis.Symplectic.Two
open Module

variable {R : ClassicalGroup} (H : R.CoverData) (D : Frame R.space)
open Real

def shear (g : R.G) (t : ℝ) :=
  g * lifted (D.dilate t) * g⁻¹ * (lifted (D.dilate t))⁻¹ * g

def slice (g : R.G) := shear D g (Real.log 2 / 4)

theorem continuous_slice : Continuous (slice D) := by unfold slice shear; fun_prop

include H in
theorem continuous_shear (g : R.G) : Continuous (shear D g) := by
  have hb := path H D.dilate_cont
  unfold shear
  exact (((continuous_const.mul hb).mul continuous_const).mul hb.inv).mul continuous_const

include H in
theorem shear_zero (g : R.G) : shear D g 0 = g := by
  simp only [shear,D.dilate_zero,at_one H,inv_one,mul_one,mul_inv_cancel,one_mul]

theorem shear_matrix (g : R.G) (t : ℝ) :
    rep R (shear D g t) = rep R g * D.dilate (t+t) * (rep R g)⁻¹ *
      (D.dilate (t+t))⁻¹ * rep R g := by
  rw [shear,map_mul,map_mul,map_mul,map_mul,map_inv,map_inv,over,D.dilate_mul]

theorem shear_keeps {g : R.G} (hg : Keeps D.X (rep R g)) (t : ℝ) :
    Keeps D.X (rep R (shear D g t)) := by
  rw [shear_matrix]
  exact (((hg.mul (D.dilate_keeps _)).mul hg.inv).mul (D.dilate_keeps _).inv).mul hg

theorem slice_levi {g : R.G} (hg : Keeps D.X (rep R g)) : D.Levi (rep R (slice D g)) := by
  rw [slice,shear_matrix]
  apply D.cancels hg
  rw [show log 2/4 + log 2/4 + (log 2/4 + log 2/4) = log 2 by ring,
    Real.exp_log (by norm_num)]

include H in
theorem slice_fixed {g : R.G} (hg : D.Levi (rep R g)) : slice D g = g := by
  have hc := lift_comm H (D.dilate_comm hg (Real.log 2/4))
  rw [slice,shear,← hc.eq,mul_inv_cancel_right,mul_inv_cancel,one_mul]

end BMSZ.Theory.SiegelSeed
