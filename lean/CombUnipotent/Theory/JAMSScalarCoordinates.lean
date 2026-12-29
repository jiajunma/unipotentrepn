import CombUnipotent.Theory.JAMSScalarCircleAction

/-! # Removing both the determinant and the phase on a positive dimensional unitary group -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.ScalarCircle

open Orbit Analysis UnitaryFock UnitaryFock.Covariant
open scoped Real

theorem wind_surjective (n : ℕ) (hn : 0 < n) (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ t, wind n t = z :=
  winding_surjective n hn z hz

theorem wind_power (n : ℕ) (t : ℝ) : wind 2 t ^ n = wind (2 * n) t := by
  rw [wind_two, wind]
  push_cast
  exact winding_double n t

/-- On the cover match the phase itself. Its square then supplies the
determinant. On the ordinary group only the determinant must be matched. -/
theorem match_coordinates {g : GroupLabel} (hn : 0 < g.2.1 + g.2.2)
    (x : Signature.group g) :
    ∃ t : ℝ, wind 2 t ^ (g.2.1 + g.2.2) = (Signature.projection g x).det ∧
      wind (if g.1 then g.2.1 + g.2.2 else 0) t = Signature.scalar g x := by
  have h := Signature.phase_eq x
  unfold Signature.Phase at h
  by_cases hp : g.1 = true
  · rw [if_pos hp] at h
    obtain ⟨t, ht⟩ := wind_surjective _ hn _ (norm_from_star _ (Opposition.scalar_unit x))
    refine ⟨t, ?_, by rw [if_pos hp, ht]⟩
    rw [← wind_det, ht, h]
  · rw [if_neg hp] at h
    have hd := Opposition.unitary_det (Signature.form_preserved x)
    obtain ⟨t, ht⟩ := wind_surjective (2 * (g.2.1 + g.2.2)) (by omega) _ (norm_from_star _ hd)
    exact ⟨t, (wind_power _ _).trans ht, by rw [if_neg hp, wind_zero, h]⟩

theorem deck_time {n : ℕ} (hn : n % 2 = 1) : wind 2 π = 1 ∧ wind n π = -1 := by
  have h (m : ℕ) : wind m π = (-1 : ℂ) ^ m := winding_pi m
  exact ⟨by rw [h] <;> norm_num, (h n).trans (odd_winding n hn)⟩

end BMSZ.Theory.Paper.JAMS.ScalarCircle
