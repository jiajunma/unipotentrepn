import CombUnipotent.Analysis.NativeRallisDilationMoments

/-! # First order approximation by the compact kernels -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Dilation
open Filter Topology MeasureTheory
open scoped Classical

open OpenCell OpenCell.Compact

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
  {S : Subgroup K} {χ : S → ℂ} {D : Finset (ℝ → K)}
  [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] (dk : Measure K) [IsFiniteMeasure dk]
  {φ : ℕ → C(K,ℂ)} {u : C(K,ℂ)} {δ : K → ℝ} {C A : ℝ}

/-- A uniform comparison near the compact stabilizer of the base point. -/
def Variation (χ : S → ℂ) (D : Finset (ℝ → K)) (u : C(K,ℂ)) (δ : K → ℝ)
    (A : ℝ) : Prop :=
  ∀ ⦃f a⦄, Bound χ D 1 f a → ∀ k z, ‖u k * f z - f (k⁻¹*z)‖ ≤ δ k * (A*a)

variable {dk}

theorem Moments.approximate (h : Moments dk χ φ u δ C) (hc : Continuous δ)
    (hA : 0 ≤ A) (hv : Variation χ D u δ A) (n : ℕ) {f : C(K,ℂ)} {a : ℝ}
    (hf : Bound χ D 1 f a) :
    ‖error dk φ n f‖ ≤ (1/2:ℝ)^n * (C*A*a) := by
  have ha := (norm_nonneg _).trans hf.zero.2
  have hC := h.nonneg
  have hi : Integrable (fun k ↦ ‖φ n k‖ * δ k) dk :=
    ((φ n).continuous.norm.mul hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro z
  rw [error,sub_apply,error_formula dk f z (h.unit n)]
  refine (norm_integral_le_of_norm_le (hi.mul_const (A*a)) ?_).trans ?_
  · filter_upwards with k
    rw [norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hv hf k z) (norm_nonneg _)
  rw [integral_mul_const]
  refine (mul_le_mul_of_nonneg_right (h.first n) (by positivity : 0 ≤ A*a)).trans ?_
  exact le_of_eq (by ring)

variable [Measure.IsMulLeftInvariant dk]

theorem Moments.step (h : Moments dk χ φ u δ C) (hc : Continuous δ)
    (hD : ∀ d ∈ D, Direction d) (hA : 0 ≤ A) (hv : Variation χ D u δ A) :
    Step χ D (error dk φ) (max (1+C) (C*A)) := by
  have hC := h.nonneg
  refine ⟨(by positivity),?_,?_,?_,?_⟩
  · intro n f hf s k
    simp only [error,sub_apply,hf s,(h.covariant n).convolve dk f s,mul_sub]
  · intro n f _
    exact (sup_bound dk f (h.mass n)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · intro n f a hf
    exact (h.approximate hc hA hv n hf).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _)
        ((norm_nonneg _).trans hf.zero.2)) (by positivity))
  intro n d hd f g he k
  exact (he k).sub (he.convolve dk (hD d hd) (φ n) k)

end BMSZ.Analysis.StarExact.Dilation
