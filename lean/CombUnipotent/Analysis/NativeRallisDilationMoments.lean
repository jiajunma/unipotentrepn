import CombUnipotent.Analysis.NativeRallisDilationConvolve

/-! # Moment bounds for the compact averaging operators -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Dilation
open Filter Topology MeasureTheory
open scoped Classical

open OpenCell OpenCell.Compact

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
  {S : Subgroup K} {χ : S → ℂ} {D : Finset (ℝ → K)}
  [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] (dk : Measure K) [IsFiniteMeasure dk]

def error (φ : ℕ → C(K,ℂ)) (n : ℕ) (f : C(K,ℂ)) := f - convolve dk (φ n) f

/-- A section with value one at the base point normalizes the averages.
The function measuring displacement can be invariant under the stabilizer. -/
structure Moments (χ : S → ℂ) (φ : ℕ → C(K,ℂ)) (u : C(K,ℂ)) (δ : K → ℝ)
    (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  covariant : ∀ n, Covariant χ (φ n)
  unit : ∀ n, (∫ k, φ n k * u k ∂dk) = 1
  mass : ∀ n, (∫ k, ‖φ n k‖ ∂dk) ≤ C
  first : ∀ n, (∫ k, ‖φ n k‖ * δ k ∂dk) ≤ (1/2:ℝ)^n * C

variable {φ : ℕ → C(K,ℂ)} {u : C(K,ℂ)} {δ : K → ℝ} {C : ℝ}

theorem sup_bound {v : C(K,ℂ)} (f : C(K,ℂ))
    (h : (∫ k, ‖v k‖ ∂dk) ≤ C) :
    ‖f - convolve dk v f‖ ≤ (1+C) * ‖f‖ := by
  have hi : Integrable (fun k ↦ ‖v k‖) dk :=
    (v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).norm
  have hp : 0 ≤ C := (integral_nonneg (fun _ ↦ norm_nonneg _)).trans h
  rw [add_mul,one_mul]
  apply (norm_sub_le _ _).trans
  apply add_le_add_right
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro z
  rw [convolve_apply]
  refine (norm_integral_le_of_norm_le (hi.mul_const ‖f‖) ?_).trans ?_
  · filter_upwards with k
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

theorem error_formula {v : C(K,ℂ)} (f : C(K,ℂ)) (z : K)
    (h : (∫ k, v k * u k ∂dk) = 1) :
    f z - convolve dk v f z = ∫ k, v k * (u k * f z - f (k⁻¹*z)) ∂dk := by
  have h₁ : Integrable (fun k ↦ v k * u k * f z) dk :=
    (show Continuous (fun k ↦ v k * u k * f z) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h₂ : Integrable (fun k ↦ v k * f (k⁻¹*z)) dk :=
    (show Continuous (fun k ↦ v k * f (k⁻¹*z)) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [mul_sub,← mul_assoc]
  rw [integral_sub h₁ h₂,integral_mul_const,h,one_mul,convolve_apply]

end BMSZ.Analysis.StarExact.Dilation
