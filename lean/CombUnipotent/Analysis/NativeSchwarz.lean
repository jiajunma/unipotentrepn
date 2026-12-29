import CombUnipotent.Analysis.PositiveCompletion
import CombUnipotent.Analysis.SphericalMean

/-! # The square of an absolute coefficient average -/

noncomputable section
namespace BMSZ.Analysis.Positive

open MeasureTheory
open scoped ComplexConjugate

variable {T P : Type} [MeasurableSpace T] {μ : Measure T}
  [NormedAddCommGroup P] [InnerProductSpace ℂ P] [CompleteSpace P]

def absolutePhase (z : ℂ) : ℂ := conj z / (‖z‖ : ℂ)

theorem absolutePhase_le (z : ℂ) : ‖absolutePhase z‖ ≤ 1 := by
  rw [absolutePhase, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_norm]
  by_cases hz : z = 0
  · simp [hz]
  rw [div_self (norm_ne_zero_iff.mpr hz)]

theorem absolutePhase_mul (z : ℂ) : absolutePhase z * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  rw [absolutePhase, div_mul_eq_mul_div, mul_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq, mul_div_cancel_right₀]
  · exact_mod_cast (norm_ne_zero_iff.mpr hz)

/-- The diagonal term on the right is a double average. This allows
a compact spherical mean to absorb one factor of the unknown bound. -/
theorem square_average (y : P) {f : T → P} (h : Integrable f μ)
    (hh : Integrable (fun s ↦ ∫ t, ‖inner ℂ (f s) (f t)‖ ∂μ) μ) :
    (∫ t, ‖inner ℂ y (f t)‖ ∂μ)^2 ≤
      ‖y‖^2 * ∫ s, ∫ t, ‖inner ℂ (f s) (f t)‖ ∂μ ∂μ := by
  let a (t : T) := absolutePhase (inner ℂ y (f t))
  have ha : AEStronglyMeasurable a μ := by
    have hm : Measurable absolutePhase :=
      (Complex.continuous_conj.measurable).div (Complex.continuous_ofReal.comp continuous_norm).measurable
    exact (hm.comp_aemeasurable (h.const_inner (𝕜 := ℂ) y).aemeasurable).aestronglyMeasurable
  have hb (t) : ‖a t‖ ≤ 1 := absolutePhase_le _
  let v (t) := a t • f t
  have hv : Integrable v μ := by
    refine h.norm.mono' (ha.smul h.aestronglyMeasurable) (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb t)
  let z := ∫ t, v t ∂μ
  have he : inner ℂ y z = ((∫ t, ‖inner ℂ y (f t)‖ ∂μ : ℝ) : ℂ) := by
    unfold z
    rw [← integral_inner hv]
    simp only [v, a, inner_smul_right, absolutePhase_mul, integral_complex_ofReal]
  have hz : ‖z‖^2 ≤ ∫ s, ∫ t, ‖inner ℂ (f s) (f t)‖ ∂μ ∂μ := by
    have hs : ‖inner ℂ z z‖ = ‖z‖^2 := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
        abs_norm]
    rw [← hs]
    conv_lhs => arg 1; rhs; unfold z
    rw [← integral_inner hv]
    apply (norm_integral_le_integral_norm _).trans
    refine integral_mono (hv.const_inner (𝕜 := ℂ) z).norm hh fun s ↦ ?_
    rw [← inner_conj_symm, Complex.norm_conj]
    unfold z
    rw [← integral_inner hv]
    apply (norm_integral_le_integral_norm _).trans
    refine integral_mono (hv.const_inner (𝕜 := ℂ) (v s)).norm
      (h.const_inner (𝕜 := ℂ) (f s)).norm fun t ↦ ?_
    simp only [v, inner_smul_left, inner_smul_right, norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg (a s)) (norm_nonneg (inner ℂ (f s) (f t)))) (hb t)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hb s))
  have hi := norm_inner_le_norm (𝕜 := ℂ) y z
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hi
  exact (pow_le_pow_left₀ (integral_nonneg fun _ ↦ norm_nonneg _) hi 2).trans
    ((mul_pow _ _ 2).le.trans (mul_le_mul_of_nonneg_left hz (sq_nonneg _)))

end BMSZ.Analysis.Positive
