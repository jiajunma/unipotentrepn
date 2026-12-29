import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Nonzero frequency and covariance for a continuous circle coefficient -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo
open MeasureTheory Set
open scoped Real

theorem nonzero_frequency (T : ℝ) [Fact (0 < T)] (f : C(AddCircle T, ℂ)) (hf : f 0 ≠ 0) :
    ∃ n : ℤ, AddCircle.fourierCoeff f n ≠ 0 := by
  by_contra hn
  have h : ∀ n : ℤ, AddCircle.fourierCoeff f n = 0 := by
    intro n
    by_contra hne
    exact hn ⟨n, hne⟩
  have hs : Summable (AddCircle.fourierCoeff f) := by
    rw [show AddCircle.fourierCoeff f = fun _ : ℤ => (0 : ℂ) from funext h]
    exact summable_zero
  have hz : HasSum (fun _ : ℤ => (0 : ℂ)) (f 0) := by
    simpa [h] using
      AddCircle.hasSum_fourier_series_apply_of_summable (f := f) hs 0
  exact hf (hz.unique hasSum_zero)

theorem cancel_frequency (T : ℝ) [Fact (0 < T)] (n : ℤ) (s : AddCircle T) :
    AddCircle.fourier n s * AddCircle.fourier (-n) s = 1 := by
  rw [← AddCircle.fourier_add, add_neg_cancel]
  simp [AddCircle.fourier_zero]

theorem rotation_frequency [Fact (0 < 2 * π)] (n : ℤ) (t : ℝ) :
    AddCircle.fourier n (t : AddCircle (2 * π)) = Complex.exp ((t : ℂ) * ((n : ℂ) * Complex.I)) := by
  rw [AddCircle.fourier_coe_apply]
  push_cast
  congr 1
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] <;> ring

theorem frequency_norm_bound (T : ℝ) [Fact (0 < T)] (f : C(AddCircle T, ℂ)) (n : ℤ) :
    ‖AddCircle.fourierCoeff f n‖ ≤ ‖f‖ := by
  have h : ∀ᵐ t ∂(@AddCircle.haarAddCircle T _),
      ‖AddCircle.fourier (-n) t • f t‖ ≤ ‖f‖ := by
    filter_upwards with t
    rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
    exact ContinuousMap.norm_coe_le_norm f t
  simpa [AddCircle.fourierCoeff, Measure.real] using
    norm_integral_le_of_norm_le_const h

theorem frequency_additive (T : ℝ) [Fact (0 < T)] (f g : C(AddCircle T, ℂ)) (n : ℤ) :
    AddCircle.fourierCoeff (f + g) n = AddCircle.fourierCoeff f n + AddCircle.fourierCoeff g n := by
  unfold AddCircle.fourierCoeff
  simp only [ContinuousMap.add_apply, smul_add]
  apply integral_add
  · exact ((AddCircle.fourier (-n)).continuous.smul f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ((AddCircle.fourier (-n)).continuous.smul g.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end BMSZ.Theory.Paper.JAMS.RankTwo
