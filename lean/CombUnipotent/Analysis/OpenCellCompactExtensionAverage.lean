import CombUnipotent.Analysis.OpenCellCompactExtensionAtlas

/-! # Schwartz averaging supplies precisely the coefficient space to extend -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing Kernel
variable {G H S X J : Type*} [Group G] [Group H] [Group S] [Group X] [Group J]
  {m : G →* H} {η : S →* H} {j : X →* H} {a : G →* J} {b : H →* J}
  {Z D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {Q : Gram.Parabolic m η j} {Y : Gram.Witt Q A B Z}
  {T : J →* ((U × D) →L[ℝ] (U × D))} {P : Subgroup J}
  {L : Type*} [Group L] {i₁ : L →* G} {j₁ : L →* X}
namespace Extension
variable {K : Type*} [Group K] {i : K →* J} {c : P →* ℂ}
variable [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace S] [IsTopologicalGroup S]
  [MeasurableSpace S] [OpensMeasurableSpace S] [MeasurableMul S]
  {ds : Measure S} [ds.IsMulLeftInvariant] [SFinite ds] [IsFiniteMeasureOnCompacts ds]
  {θ : S → ℂ} {u : H → ℂ}
  (hB : IsProperMap (graph B)) (hη : IsProperMap η) (hθ : Packing.Polynomial B η θ)
  (hc : Continuous θ) (hu : Decays B u) (hv : Continuous u)

omit [SFinite ds] [IsFiniteMeasureOnCompacts ds] [IsTopologicalGroup S] [TopologicalSpace S]
    [OpensMeasurableSpace S] [TopologicalSpace H] [IsTopologicalGroup H] in
theorem covariance
    (h : ∀ z, b z ∈ P ↔ ∃ s, z = η s)
    (ht : ∀ s, c ⟨b (η s),(h _).mpr ⟨s,rfl⟩⟩ = θ s) (u : H → ℂ) :
    Compatible b c (Packing.average ds η θ u) := by
  intro t x y e
  have he : b (x*y⁻¹) = t := by rw [map_mul,map_inv,e,mul_inv_cancel_right]
  obtain ⟨s,hs⟩ := (h _).mp (he.symm ▸ t.prop)
  have hm (l : S) : θ (s*l) = c t * θ l := by
    rw [← ht,← ht,← map_mul]
    congr 1
    apply Subtype.ext
    change b (η (s*l)) = (t : J)*b (η l)
    rw [map_mul,map_mul,← hs,he]
  rw [mul_inv_eq_iff_eq_mul.mp hs,Packing.average,← integral_mul_left_eq_self _ s,
    Packing.average,← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun l ↦ by simp [hm,mul_inv_rev,mul_assoc]

include hB hη hθ hc hu hv
variable (Y : Gram.Witt Q A B Z)
include Y

omit [FiniteDimensional ℝ Z] in
theorem average_fast [TopologicalSpace X] [CompactSpace X] (hj : Continuous j) :
    Fast (rep m j) (gauge m B) (average ds η θ u) := by
  obtain ⟨C,hC,hg⟩ := Y.blocks.bounded
  intro n
  obtain ⟨D,hD⟩ := Y.blocks.average_bound (ds := ds) hB hη hθ hc hu hv hj n
  refine ⟨C^n*D,fun z ↦ ?_⟩
  calc
    _ ≤ (C * height A z.2)^n * ‖average ds η θ u (rep m j z)‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (size_pos _ _).le (hg _) _) (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hD z.2 z.1).2 (pow_nonneg hC _)

omit [FiniteDimensional ℝ Z] in
theorem average_continuous [FirstCountableTopology H] :
    Continuous (average ds η θ u) := by
  have := Packing.locallyCompact hB
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  obtain ⟨D,hD,hx⟩ := exists_compact_mem_nhds x
  have := isCompact_iff_compactSpace.mp hD
  obtain ⟨n,hn⟩ := Packing.subgroup (ds := ds) hB hη
  obtain ⟨C,hC⟩ := Y.blocks.majorant hB (continuous_subtypeVal (p := (· ∈ D))) hθ hu 0 n
  apply continuousAt_of_dominated (F := fun y s ↦ θ s * u (η s⁻¹*y)) _ _ (hn.const_mul C)
  · exact Eventually.of_forall fun _ ↦
      (continuous_const.mul (hv.comp (continuous_const.mul continuous_id))).continuousAt
  · exact Eventually.of_forall fun _ ↦ (hc.mul
      (hv.comp ((hη.continuous.comp continuous_inv).mul continuous_const))).aestronglyMeasurable
  · filter_upwards [hx] with y hy
    exact Eventually.of_forall fun s ↦ by
      simpa [argument] using hC 1 ⟨y,hy⟩ s

end Extension
end Compact
end BMSZ.Analysis.OpenCell
