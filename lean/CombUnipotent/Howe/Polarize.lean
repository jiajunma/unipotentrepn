import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Complexifying a scalar moment identity

For continuous real and imaginary parts on a compact domain, moments
of their linear combination are polynomials in the coefficient. Thus an
identity valid for every real coefficient holds also at the imaginary unit.
-/

noncomputable section
namespace BMSZ.Howe.Radial
open MeasureTheory Polynomial

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [OpensMeasurableSpace K] (μ : Measure K) [IsFiniteMeasure μ]
  {a b : K → ℂ}

theorem moment_polynomial (ha : Continuous a) (hb : Continuous b) (d : ℕ) :
    ∃ p : ℂ[X], ∀ t : ℂ, (∫ x, (a x + t * b x) ^ d ∂μ) = p.eval t := by
  let f := fun i x ↦ b x ^ i * a x ^ (d-i) * (d.choose i : ℂ)
  have hc (i) : Continuous (f i) := ((hb.pow _).mul (ha.pow _)).mul continuous_const
  refine ⟨∑ i ∈ Finset.range (d+1), X ^ i * C (∫ x, f i x ∂μ), fun t ↦ ?_⟩
  have hi (i) : Integrable (fun x ↦ t ^ i * f i x) μ :=
    ((hc i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  have h (x) : (a x + t * b x) ^ d =
      ∑ i ∈ Finset.range (d+1), t ^ i * f i x := by
    rw [add_comm, add_pow]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [f, mul_pow, mul_assoc]
  simp_rw [h]
  rw [integral_finsetSum _ (fun i _ ↦ hi i), eval_finsetSum]
  simp only [eval_mul, eval_pow, eval_X, eval_C, integral_const_mul]

theorem complexify (ha : Continuous a) (hb : Continuous b) (n : ℕ) (c : ℂ)
    (h : ∀ t : ℝ, (∫ x, (a x + (t : ℂ) * b x) ^ (2*n) ∂μ) =
      c * (∫ x, (a x + (t : ℂ) * b x) ^ 2 ∂μ) ^ n) (t : ℂ) :
    (∫ x, (a x + t * b x) ^ (2*n) ∂μ) = c * (∫ x, (a x + t * b x) ^ 2 ∂μ) ^ n := by
  obtain ⟨p, hp⟩ := moment_polynomial μ ha hb (2*n)
  obtain ⟨q, hq⟩ := moment_polynomial μ ha hb 2
  have he : p = C c * q ^ n := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective Complex.ofReal_injective)
    rintro _ ⟨r, rfl⟩
    simp only [Set.mem_setOf_eq, eval_mul, eval_pow, eval_C, ← hp, ← hq]
    exact h r
  rw [hp, hq, he, eval_mul, eval_C, eval_pow]

end BMSZ.Howe.Radial
