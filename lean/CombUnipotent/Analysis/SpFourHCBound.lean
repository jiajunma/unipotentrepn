import CombUnipotent.Analysis.SpFourHCVolume
import CombUnipotent.Analysis.WallHCGrowth

/-! # Harish-Chandra upper bound along the first wall for the quaternionic four-space -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.SpFour.Tube
open Real MeasureTheory
open QMat (H)
open QFour (E)
open QFour.Tube (radial_pos radialConstant radial_bound)
open scoped ENNReal

theorem mean_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ, 0 ≤ t → mean t E ≤ A * (1+t)^3 := by
  let V := volume (Metric.closedBall (0:H) 1)
  have hV : V ≠ ∞ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hb : 0 < base.toReal := ENNReal.toReal_pos base_pos.ne' base_finite
  have hr := radial_pos
  have hconst := constant_pos
  refine ⟨4 * constant * radialConstant^2 * (1 + V.toReal) / base.toReal,by positivity,?_⟩
  intro t ht
  obtain ⟨ε,hε,hε',hs⟩ := tube_estimate t
  let B := ENNReal.ofReal (2*ε)
  have h : base * B * ENNReal.ofReal (mean t E / 2) ≤
      2 * (ENNReal.ofReal (radialConstant * (1+t)) ^ 2 * V *
        (ENNReal.ofReal (constant*(1+t)) * B)) := by
    apply le_trans (mul_le_mul_of_nonneg_right (tube_volume_lower hε') (by positivity))
    refine hs.trans ((split_integral t ε).trans ?_)
    gcongr
    apply (majorize t ε).trans
    gcongr
    · exact radial_bound ht
    · exact clip_bound ht
  have hB : B ≠ ∞ := ENNReal.ofReal_ne_top
  have hp : 0 < B.toReal := ENNReal.toReal_pos (by unfold B; positivity) hB
  have hm := mean_pos t E
  have hh := ENNReal.toReal_mono (by finiteness) h
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity :
    0 ≤ mean t E / 2),ENNReal.toReal_ofReal (by positivity : 0 ≤ radialConstant * (1+t)),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ constant*(1+t)), ENNReal.toReal_ofNat] at hh
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hb).mpr
  apply le_of_mul_le_mul_right _ hp
  linarith only [hh,show 0 ≤ constant * radialConstant ^ 2 * (1+t)^3 * B.toReal by positivity]

end BMSZ.Analysis.Principal.Model.SpFour.Tube

namespace BMSZ.Analysis.Principal.Model.SpFour
open Real

/-- First wall of Sp(2,2). The profile is the compact integral of the flag weight. -/
theorem xi_wall : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
    xi (Principal.wall t) ≤ C * (1+t)^3 * exp (-7*t) := by
  obtain ⟨A,hA,h⟩ := Tube.mean_bound
  refine ⟨256*A, by positivity, fun t ht ↦ (mean_wall ht).trans ?_⟩
  calc
    _ ≤ 256 * exp (-7*t) * (A * (1+t)^3) := by gcongr; exact h t ht
    _ = _ := by ring

theorem xi_upper : WallHC.Upper xi := by
  obtain ⟨C,hC,h⟩ := xi_wall
  exact ⟨C,hC,fun t ht ↦ h t (zero_le_one.trans ht)⟩

theorem xi_positive (t : Coord 2) : 0 < xi t := (exp_pos _).trans_le (xi_lower t)

end BMSZ.Analysis.Principal.Model.SpFour
