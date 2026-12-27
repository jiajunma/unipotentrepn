import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzQuotient

/-! # Conversion to the open-cell right-translation convention -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel MeasureTheory Filter Topology Metric
open scoped Classical

namespace Packing
open ContDiff

variable {H S D L F T J : Type*} [Group H] [TopologicalSpace H] [Group S] [MeasurableSpace S]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [AddCommGroup L] [Module ℂ L] [UniformSpace L] [IsUniformAddGroup L]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  {B : H →* (D →L[ℝ] D)} {η : S →* H} {ds : Measure S} {θ : S → ℂ}
  {q : J → T → H} {v : F → H → ℂ}
variable [IsTopologicalGroup H] (Z : Source L B η ds θ q v)

include Z in
omit [IsUniformAddGroup L] [IsUniformAddGroup F] in
theorem Source.compactImage {ev : H → F →L[ℂ] ℂ} (he : ∀ y f, ev y f = v f y) :
    CompactImage ds η θ q ev := by
  intro f hf hd
  have hk : HasCompactSupport (fun h ↦ f h⁻¹) := hf.comp_homeomorph (Homeomorph.inv H)
  obtain ⟨u,hu⟩ := Z.compact _ hk (fun j ↦ by
    simp only [inv_inv]
    exact hd j)
  refine ⟨Z.map u,fun y ↦ ?_⟩
  rw [he,Z.average_eq]
  simp only [hu,inv_inv]

variable {G E W : Type*} [Group G]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Model H H F W χ ρ}


omit [IsUniformAddGroup L] in
theorem Source.induced (Y : Source L B η ds θ q M.value) :
    Induced M B η ds θ := by
  intro f
  obtain ⟨u,rfl⟩ := Y.onto f
  exact ⟨_,(Y.continuous u).comp continuous_inv,Y.inverse_decay u,Y.average_eq u⟩

end Packing
end BMSZ.Analysis.OpenCell.Induction
