import CombUnipotent.Analysis.PrincipalWittChord

/-!
# The AN integral in dimensions one and three
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Polar
open MeasureTheory MeasureTheory.Measure Real Set
open scoped ENNReal
variable {d : ℕ}

def tilt (d : ℕ) := if d = 1 then (0:ℝ) else 1
def slice (d : ℕ) (F : ℝ → ℝ≥0∞) (s : ℝ) := ∫⁻ z : Coord d, F (stretch s z)
def shift (d : ℕ) (F : ℝ → ℝ≥0∞) (t : ℝ) :=
  ENNReal.ofReal (exp (-(d*t))) * slice d F (chord t)

theorem tilt_nonneg (d : ℕ) : 0 ≤ tilt d := by unfold tilt; split <;> simp

theorem slice_meas (d : ℕ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    Measurable (slice d F) :=
  (hF.comp (stretch_cont (d := d)).measurable).lintegral_prod_right'

theorem shift_meas (d : ℕ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    Measurable (shift d F) :=
  (show Measurable (fun t : ℝ ↦ ENNReal.ofReal (exp (-(d*t)))) by fun_prop).mul
    ((slice_meas d hF).comp chord_cont.measurable)

theorem slice_even (d : ℕ) (F : ℝ → ℝ≥0∞) (s : ℝ) : slice d F (-s) = slice d F s := by
  simp [slice,stretch]

theorem scaled (d : ℕ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) (t : ℝ) :
    (∫⁻ z : Coord d, F (stretch (chord t) (exp t • z))) = shift d F t := by
  have h : Measurable (fun z : Coord d ↦ F (stretch (chord t) z)) :=
    hF.comp (stretch_cont.comp (continuous_const.prodMk continuous_id)).measurable
  rw [← lintegral_map h (measurable_const_smul (exp t)),
    Measure.map_addHaar_smul _ (exp_pos _).ne',lintegral_smul_measure]
  rw [abs_of_pos (by positivity),← exp_natCast_mul,← exp_neg]
  simp [Coord,shift,slice,smul_eq_mul]

theorem pair_factor (hd : d = 1 ∨ d = 3) (t : ℝ) :
    exp (-(d*t)) + exp (d*t) = speed t * (1+tilt d*chord t ^ 2) := by
  rcases hd with rfl | rfl
  · simp [tilt,speed,add_comm]
  · have h : exp t * exp (-t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    rw [show -((3 : ℕ)*t) = (3 : ℕ)*(-t) by ring,exp_natCast_mul,exp_natCast_mul]
    simp only [tilt,show ¬(3:ℕ) = 1 by decide,ite_false,one_mul,chord,speed]
    linear_combination (exp t+exp (-t))*h

theorem shift_pair (hd : d = 1 ∨ d = 3) (F : ℝ → ℝ≥0∞) (t : ℝ) :
    shift d F t + shift d F (-t) =
      ENNReal.ofReal (speed t) * (multiplier (tilt d) (chord t) * slice d F (chord t)) := by
  rw [shift,shift,chord_neg,slice_even,mul_neg,neg_neg,← add_mul,
    ← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le,pair_factor hd,
    ENNReal.ofReal_mul (speed_pos _).le,mul_assoc]
  rfl

theorem reduced (hd : d = 1 ∨ d = 3) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    2 * (∫⁻ t : ℝ, ∫⁻ z : Coord d, F (stretch (chord t) (exp t • z))) =
      ∫⁻ x : Coord (d+1), multiplier (tilt d/(d+1)) (len x) * F (len x) := by
  simp_rw [scaled d F hF]
  rw [two_mul]
  have h : (∫⁻ t, shift d F (-t)) = ∫⁻ t, shift d F t :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp (shift_meas d hF)
  calc
    _ = ∫⁻ t, shift d F t + shift d F (-t) := by rw [lintegral_add_left (shift_meas d hF),h]
    _ = ∫⁻ s, multiplier (tilt d) s * slice d F s := by
      simp_rw [shift_pair hd]
      exact (substitute (fun s ↦ multiplier (tilt d) s * slice d F s)).symm
    _ = _ := by
      rw [← average d (tilt_nonneg _) F hF]
      apply lintegral_congr
      intro s
      unfold slice
      have hs : Measurable (fun z : Coord d ↦ F (stretch s z)) :=
        hF.comp (stretch_cont.comp (continuous_const.prodMk continuous_id)).measurable
      exact (lintegral_const_mul _ hs).symm

end BMSZ.Analysis.Principal.Model.Polar
