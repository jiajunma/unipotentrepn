import CombUnipotent.Analysis.NativeRallisDilationFrame

/-! # Local connectedness and first differences in the compact frame -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Dilation
open Filter Topology MeasureTheory
open scoped Classical

open OpenCell OpenCell.Compact
variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K]
  {S : Subgroup K} {χ : S → ℂ} {D : Finset (ℝ → K)}
  {f g : C(K,ℂ)} {d : ℝ → K} {a : ℝ}
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {T : K →* A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → K}
variable [CompleteSpace E]

def ConnectedAtOne (K : Type*) [Group K] [TopologicalSpace K] : Prop :=
  ∀ U ∈ 𝓝 (1:K), ∃ V ∈ 𝓝 (1:K), V ⊆ U ∧ IsPreconnected V

omit [CompactSpace K] in
theorem connected (hu : Extension.Product {d | Direction d} u)
    (F : Extension.MatrixFrame T u) (hc : Continuous T) : ConnectedAtOne K := by
  obtain ⟨v,_,_,hv,hc',he⟩ := recover_frame hu F hc
  intro U hU
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp
    ((hu.continuous.tendsto' 0 1 hu.zero) hU)
  refine ⟨u '' Metric.ball 0 ε,?_,Set.image_subset_iff.mpr h,
    (convex_ball (0:E) ε).isPreconnected.image _ hu.continuous.continuousOn⟩
  have hv' : Tendsto v (𝓝 1) (𝓝 0) := by simpa only [hv] using hc'.tendsto
  filter_upwards [he,hv' (Metric.ball_mem_nhds _ hε)] with k hk hk'
  exact ⟨v k,hk',hk.1⟩

def MatrixBound (T : K →* A) (D : Finset (ℝ → K)) (C : ℝ) : Prop :=
  ∀ᶠ k in 𝓝 (1:K), ∀ ⦃f a⦄, Slope D f a → ∀ z, ‖f (z*k) - f z‖ ≤ C * ‖T k-1‖ * a

theorem matrix_bound (hu : Extension.Product {d | Direction d} u)
    (F : Extension.MatrixFrame T u) (hc : Continuous T) :
    ∃ (D : Finset (ℝ → K)) (C : ℝ), 0 ≤ C ∧ (∀ d ∈ D, Direction d) ∧ MatrixBound T D C := by
  obtain ⟨v,c,hc,_,_,he⟩ := recover_frame hu F hc
  obtain ⟨D,b,hb,hD,h⟩ := word_bound hu
  refine ⟨D,b*c,by positivity,hD,?_⟩
  unfold MatrixBound
  filter_upwards [he] with k hk
  intro f a hf z
  have H := h hf (v k) z
  rw [hk.1] at H
  rw [mul_assoc b c]
  exact H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk.2 hb) hf.1)

omit [NormedAlgebra ℝ A] [IsTopologicalGroup K] in
theorem matrix_max (hT : Continuous T) : ∃ b : ℝ, 0 ≤ b ∧ ∀ k, ‖T k‖ ≤ b := by
  obtain ⟨b,hb⟩ := (isCompact_range hT.norm).bddAbove
  have h (k) : ‖T k‖ ≤ b := hb ⟨k,rfl⟩
  exact ⟨b,(norm_nonneg _).trans (h 1),h⟩

theorem conjugate_near {U : Set K} (hU : U ∈ 𝓝 1) :
    ∀ᶠ k in 𝓝 (1:K), ∀ z : K, z⁻¹ * k * z ∈ U := by
  suffices h : ∀ᶠ k in 𝓝 (1:K), ∀ z ∈ Set.univ, z⁻¹ * k * z ∈ U from
    h.mono fun k hk z ↦ hk z (Set.mem_univ _)
  apply isCompact_univ.eventually_forall_of_forall_eventually
  intro z _
  have h : Continuous (fun p : K × K ↦ p.2⁻¹ * p.1 * p.2) := by fun_prop
  exact h.tendsto' (1,z) 1 (by simp) hU

end BMSZ.Analysis.StarExact.Dilation
