import CombUnipotent.Analysis.NativeRallisDilationWord

/-! # Recover compact frame coordinates with a linear error bound -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Dilation
open Filter Topology MeasureTheory
open scoped Classical

open scoped NNReal
open OpenCell OpenCell.Compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem strict_control {F : E → E}
    (h : HasStrictFDerivAt F (ContinuousLinearMap.id ℝ E) 0) :
    ∃ U ∈ 𝓝 (0:E), ∀ x ∈ U, ∀ y ∈ U, ‖x-y‖ ≤ 2 * ‖F x - F y‖ := by
  obtain ⟨U,hU,hu⟩ := h.approximates_deriv_on_nhds (c := 1/2) (Or.inr (by norm_num))
  refine ⟨U,hU,fun x hx y hy ↦ ?_⟩
  have he : ‖F x - F y - (x-y)‖ ≤ (1/2:ℝ) * ‖x-y‖ := by
    simpa using hu x hx y hy
  have ha : ‖x-y‖ ≤ ‖F x-F y - (x-y)‖ + ‖F x-F y‖ := by
    rw [norm_sub_rev (F x - F y)]
    exact norm_le_norm_sub_add _ _
  linarith

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {T : K →* A}
  {u : E → K} [CompleteSpace E]

theorem recover_frame (hu : Extension.Product {d | Direction d} u)
    (F : Extension.MatrixFrame T u) (hc : Continuous T) :
    ∃ (v : K → E) (C : ℝ), 0 ≤ C ∧ v 1 = 0 ∧ ContinuousAt v 1 ∧
      ∀ᶠ k in 𝓝 (1:K), u (v k) = k ∧ ‖v k‖ ≤ C * ‖T k - 1‖ := by
  obtain ⟨v,hv,hc',he,_⟩ := F.inverse hc.continuousAt hu.continuous.continuousAt hu.zero
  let L := F.rank.symm.toContinuousLinearMap.comp F.proj
  have hf : HasStrictFDerivAt (L ∘ T ∘ u) (ContinuousLinearMap.id ℝ E) 0 := by
    refine (F.rank.symm.toContinuousLinearMap.comp_hasStrictFDerivAt F.tangent).congr_fderiv ?_
    ext x
    exact F.rank.symm_apply_apply x
  obtain ⟨U,hU,ht⟩ := strict_control hf
  refine ⟨v,2*‖L‖,by positivity,hv,hc',?_⟩
  have hv' : Tendsto v (𝓝 1) (𝓝 0) := hv ▸ hc'.tendsto
  filter_upwards [he,hv'.eventually hU] with k hk hk'
  have h := ht _ hk' 0 (mem_of_mem_nhds hU)
  simp only [Function.comp_apply,hk,hu.zero,map_one,sub_zero,← map_sub] at h
  rw [mul_assoc]
  exact ⟨hk,h.trans (mul_le_mul_of_nonneg_left (L.le_opNorm _) (by norm_num))⟩

end BMSZ.Analysis.StarExact.Dilation
