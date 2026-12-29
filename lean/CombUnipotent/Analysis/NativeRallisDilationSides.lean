import CombUnipotent.Analysis.NativeRallisDilationLocal

/-! # Transport of first differences under compact conjugation -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Dilation
open Filter Topology MeasureTheory
open scoped Classical

open OpenCell OpenCell.Compact
variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K]
  {S : Subgroup K} {χ : S → ℂ} {D : Finset (ℝ → K)}
  {f g : C(K,ℂ)} {d : ℝ → K} {a : ℝ}
variable {A : Type*} [NormedRing A] {T : K →* A}
variable {C : ℝ}

omit [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K] in
theorem conjugate_norm {b : ℝ} (hb : 0 ≤ b) (hc : ∀ k, ‖T k‖ ≤ b) (k z : K) :
    ‖T (z⁻¹*k*z) - 1‖ ≤ b*b*‖T k-1‖ := by
  have he : T (z⁻¹*k*z) - 1 = T z⁻¹ * (T k - 1) * T z := by
    rw [map_mul,map_mul,mul_sub,mul_one,sub_mul,← map_mul T z⁻¹ z,
      inv_mul_cancel,map_one]
  rw [he]
  refine (norm_mul_le _ _).trans
    ((mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _))) (hc _) (norm_nonneg _)
      (mul_nonneg hb (norm_nonneg _))).trans ?_)
  exact le_of_eq (by ring)

theorem MatrixBound.sides (h : MatrixBound T D C) (hc : Continuous T) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in 𝓝 (1:K), ∀ ⦃f a⦄, Slope D f a → ∀ z,
      ‖f (z*k) - f z‖ ≤ B * ‖T k-1‖ * a ∧ ‖f (k*z) - f z‖ ≤ B * ‖T k-1‖ * a := by
  obtain ⟨b,hb,hb'⟩ := matrix_max hc
  refine ⟨max C (C*(b*b)),by positivity,?_⟩
  have h' := conjugate_near (U := {k | ∀ ⦃f a⦄, Slope D f a →
    ∀ z, ‖f (z*k) - f z‖ ≤ C * ‖T k-1‖ * a}) h
  unfold MatrixBound at h
  filter_upwards [h,h'] with k hk hg
  intro f a hf z
  refine ⟨(hk hf z).trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) hf.1
  have hv := hg z hf z
  rw [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul] at hv
  refine hv.trans (mul_le_mul_of_nonneg_right ?_ hf.1)
  refine (mul_le_mul_of_nonneg_left (conjugate_norm hb hb' k z) hC).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

end BMSZ.Analysis.StarExact.Dilation
