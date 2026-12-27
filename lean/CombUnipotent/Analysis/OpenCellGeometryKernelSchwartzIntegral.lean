import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzDecay

/-! # Absolute convergence and rapid decay of the scalar induction integral -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel MeasureTheory Filter Topology Metric
open scoped Classical

namespace Packing
variable {G H S U D : Type*} [Group G] [Group H] [Group S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {A : G → U →L[ℝ] U} {B : H →* (D →L[ℝ] D)} {ι : G →* H} {η : S →* H}
variable [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace S]
  [IsTopologicalGroup S] [MeasurableSpace S] [OpensMeasurableSpace S] [MeasurableMul S]
  [FiniteDimensional ℝ D] {ds : Measure S} [ds.IsMulLeftInvariant]
  [IsFiniteMeasureOnCompacts ds] [SFinite ds] {θ : S → ℂ} {u : H → ℂ}


def average (ds : Measure S) (η : S →* H) (θ : S → ℂ) (u : H → ℂ) (y : H) : ℂ :=
  ∫ s, θ s * u (η s⁻¹ * y) ∂ds

omit [IsTopologicalGroup H] [IsTopologicalGroup S] in
theorem subgroup (hp : IsProperMap (graph B)) (he : IsProperMap η) :
    ∃ k : ℕ, Integrable (fun s ↦ (size B (η s) ^ k)⁻¹) ds := by
  have h : graph (B.comp η) = graph B ∘ η := by
    ext s <;> simp [graph,map_inv]
  obtain ⟨k,hk⟩ := size_integrable (B.comp η) ds (h.symm ▸ hp.comp he)
  unfold size at *
  rw [h] at hk
  exact ⟨k,hk⟩

namespace Blocks
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] (P : Blocks A B ι η)

include P in
theorem average_bound (hp : IsProperMap (graph B)) (he : IsProperMap η)
    (hθ : Polynomial B η θ) (hc : Continuous θ) (hu : Decays B u) (hv : Continuous u)
    {y : X → H} (hy : Continuous y) (n : ℕ) :
    ∃ C : ℝ, ∀ g x,
      Integrable (fun s ↦ θ s * u (argument ι η y g x s)) ds ∧
      height A g ^ n * ‖average ds η θ u (ι g⁻¹ * y x)‖ ≤ C := by
  obtain ⟨k,hk⟩ := subgroup (ds := ds) hp he
  obtain ⟨R,hR⟩ := P.majorant hp hy hθ hu n k
  let b (s) := R * (size B (η s) ^ k)⁻¹
  have hb : Integrable b ds := hk.const_mul R
  refine ⟨∫ s, b s ∂ds,fun g x ↦ ?_⟩
  let f (s) := θ s * u (argument ι η y g x s)
  have h₀ : 0 < height A g ^ n := pow_pos (height_pos _ _) _
  have h₁ : Continuous f :=
    hc.mul (hv.comp ((he.continuous.comp continuous_inv).mul continuous_const))
  have h₂ (s) : ‖f s‖ ≤ (height A g ^ n)⁻¹ * b s := (le_inv_mul_iff₀ h₀).mpr (hR g x s)
  refine ⟨(hb.const_mul _).mono' h₁.aestronglyMeasurable (Eventually.of_forall h₂),?_⟩
  have h₃ := norm_integral_le_of_norm_le (hb.const_mul _) (Eventually.of_forall h₂)
  rw [integral_const_mul] at h₃
  exact (le_inv_mul_iff₀ h₀).mp h₃

end Blocks
end Packing
end BMSZ.Analysis.OpenCell.Induction
