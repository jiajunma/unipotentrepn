import CombUnipotent.Symmetric.MarkedSmoothSegmentFactors

/-! # Smooth factorization in real coordinates and evaluation by invariant fields -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV
open scoped LieGroup Manifold ContDiff
open MeasureTheory Set Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type} [Fintype ι] {A : SmoothGroup}

/-- The factors are integrals of derivatives along the segment from the
base point. The formula also applies when the basis is empty. -/
theorem smooth_test_expansion (B : Basis ι ℝ E) (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (y : E) :
    ∃ g : ι → E → ℝ, (∀ i, ContDiff ℝ ∞ (g i)) ∧
      (∀ i, g i y = fderiv ℝ f y (B i)) ∧
      ∀ x, f x - f y = ∑ i, (B.coord i x - B.coord i y) * g i x := by
  let p (v : E) (u : E × ℝ) := fderiv ℝ f (y + u.2 • (u.1 - y)) v
  have hp (v : E) : ContDiff ℝ ∞ (p v) := segment_slope_smooth f hf y v
  let g (i : ι) (x : E) := ∫ t in (0 : ℝ)..1, p (B i) (x, t)
  refine ⟨g, fun i ↦ smooth_segment_integral (hp (B i)), fun i ↦
    segment_factor_at f y (B i), ?_⟩
  intro x
  have hq (v : E) : Continuous (fun t ↦ p v (x, t)) :=
    (hp v).continuous.comp (continuous_const.prodMk continuous_id)
  rw [← segment_slope_difference f x y _ (hq (x - y)) (segment_derivative f hf y (x - y))]
  rw [← segment_integral_expand (fun i t ↦ p (B i) (x, t))
    (fun i ↦ B.coord i x - B.coord i y) (fun i ↦ hq (B i))]
  congr 1
  funext t
  exact segment_expand_direction B (fderiv ℝ f (y + t • (x - y))) x y

/-- Pull a smooth real function back along the given matrix coordinates. -/
def real_test {c : A.G → E} (hc : ContMDiff 𝓘(ℝ,A.E) 𝓘(ℝ,E) ∞ c)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) : A.Test :=
  ⟨fun a ↦ f (c a), smooth_real_pullback hc hf⟩

variable [FiniteDimensional ℝ E] {c : A.G → E}

/-- Evaluate at the identity by expanding the pulled-back test in a finite sum. -/
theorem coordinate_test_chain (B : Basis ι ℝ E) (hc : ContMDiff 𝓘(ℝ,A.E) 𝓘(ℝ,E) ∞ c)
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (X : A.lie) :
    X (real_test hc hf) 1 =
      ∑ i, X (real_test hc (smooth_real_coordinate B i)) 1 * fderiv ℝ f (c 1) (B i) := by
  obtain ⟨g, hg, hv, he⟩ := smooth_test_expansion B f hf (c 1)
  let u (i : ι) := real_test hc (smooth_real_coordinate B i)
  let v (i : ι) := real_test hc (hg i)
  have eq : real_test hc hf - f (c 1) • (1 : A.Test) =
      ∑ i, (u i - (u i 1) • (1 : A.Test)) * v i := by
    ext a
    rw [sum_real_test_apply]
    change f (c a) - f (c 1) * 1 =
      ∑ i, (B.coord i (c a) - B.coord i (c 1) * 1) * g i (c a)
    simpa only [mul_one] using he (c a)
  have ht := congrArg (fun p : A.Test ↦ X p 1) eq
  simp only [map_sub, derivation_real_constant, sub_zero, map_sum, sum_real_test_apply,
    test_centered_product] at ht
  refine ht.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  exact congrArg (fun z ↦ X (u i) 1 * z) (hv i)

theorem coordinate_test_zero (B : Basis ι ℝ E) (hc : ContMDiff 𝓘(ℝ,A.E) 𝓘(ℝ,E) ∞ c)
    (X : A.lie) (h : ∀ i, X (real_test hc (smooth_real_coordinate B i)) 1 = 0)
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) : X (real_test hc hf) 1 = 0 := by
  rw [coordinate_test_chain B hc f hf X]
  simp only [h, zero_mul, Finset.sum_const_zero]

end BMSZ.Counting.Symmetric.Marked.Cartan
