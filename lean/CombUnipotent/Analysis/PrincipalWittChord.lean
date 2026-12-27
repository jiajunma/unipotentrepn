import CombUnipotent.Analysis.PrincipalWittAverage

/-!
# The hyperbolic radial change of variables
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Polar
open MeasureTheory MeasureTheory.Measure Real Set
open scoped ENNReal

def chord (t : ℝ) := exp t - exp (-t)
def speed (t : ℝ) := exp t + exp (-t)
def radius (s : ℝ) := log ((s+√(4+s^2))/2)

theorem speed_pos (t : ℝ) : 0 < speed t := by unfold speed; positivity

theorem chord_zero : chord 0 = 0 := by simp [chord]

theorem chord_neg (t : ℝ) : chord (-t) = -chord t := by simp [chord]

theorem chord_strict : StrictMono chord := by
  intro a b h
  exact sub_lt_sub (exp_lt_exp.mpr h) (exp_lt_exp.mpr (neg_lt_neg h))

theorem chord_nonneg {t : ℝ} : 0 ≤ chord t ↔ 0 ≤ t := by
  rw [← chord_strict.le_iff_le (a := 0) (b := t),chord_zero]

theorem radius_cont : Continuous radius := by
  have h (s : ℝ) : 0 < (s+√(4+s^2))/2 := by
    have : -s < √(4+s^2) := lt_sqrt_of_sq_lt (by nlinarith)
    linarith
  exact Continuous.log (by fun_prop) (fun s ↦ (h s).ne')

theorem chord_radius (s : ℝ) : chord (radius s) = s := by
  let a := (s+√(4+s^2))/2
  have ha : 0 < a := by
    have : -s < √(4+s^2) := lt_sqrt_of_sq_lt (by nlinarith)
    unfold a
    linarith
  have h : a * a - 1 = s * a := by
    unfold a
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 4+s^2 by positivity)]
  change exp (log a) - exp (-log a) = _
  rw [exp_neg,exp_log ha]
  apply mul_right_cancel₀ ha.ne'
  rw [sub_mul,inv_mul_cancel₀ ha.ne']
  exact h

theorem radius_chord (t : ℝ) : radius (chord t) = t :=
  chord_strict.injective (chord_radius _)

theorem chord_deriv (t : ℝ) : HasDerivAt chord (speed t) t := by
  have h := (Real.hasDerivAt_exp t).sub ((hasDerivAt_id' t).neg.exp)
  rw [mul_neg_one,sub_neg_eq_add] at h
  exact h

theorem chord_cont : Continuous chord := continuous_iff_continuousAt.mpr fun t ↦
  (chord_deriv t).continuousAt

theorem substitute (f : ℝ → ℝ≥0∞) :
    (∫⁻ s, f s) = ∫⁻ t, ENNReal.ofReal (speed t) * f (chord t) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun x _ ↦ (chord_deriv x).hasDerivWithinAt) chord_strict.injective.injOn f
  have hs : Function.Surjective chord := fun s ↦ ⟨radius s,chord_radius _⟩
  simpa only [image_univ,hs.range_eq,Measure.restrict_univ,abs_of_pos (speed_pos _)] using h

theorem substitute_pos (f : ℝ → ℝ≥0∞) :
    (∫⁻ s in Ici 0, f s) = ∫⁻ t in Ici 0, ENNReal.ofReal (speed t) * f (chord t) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Ici (a := 0))
    (fun x _ ↦ (chord_deriv x).hasDerivWithinAt) chord_strict.injective.injOn f
  have hs : chord '' Ici 0 = Ici 0 := by
    ext s
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact chord_nonneg.mpr ht
    · intro ht
      exact ⟨radius s,chord_nonneg.mp ((chord_radius s).symm ▸ (show 0 ≤ s from ht)),
        chord_radius _⟩
  simpa only [hs,abs_of_pos (speed_pos _)] using h

theorem speed_sq (t : ℝ) : speed t ^ 2 = 4+chord t ^ 2 := by
  have h : exp t * exp (-t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  unfold speed chord
  nlinarith

theorem double_sinh (t : ℝ) : sinh (2*t) = chord t * speed t / 2 := by
  rw [sinh_eq,speed,chord,show 2*t = t+t by ring,neg_add,exp_add,exp_add]
  ring

end BMSZ.Analysis.Principal.Model.Polar
