import CombUnipotent.Theory.WavefrontColumnIdentity

/-! # A common neighbourhood for all probes on a compact set -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open MeasureTheory Filter Topology
open scoped Classical NNReal ENNReal

variable {P : Type} [TopologicalSpace P] {E : Type} [AddCommGroup E] [Module ℂ E]
    [UniformSpace E] [IsUniformAddGroup E] [PolynormableSpace ℂ E]
    [CompleteSpace E] [FirstCountableTopology E]

theorem compact_probes (L : P → E →L[ℂ] ℂ) (hc : ∀ x, Continuous (fun z ↦ L z x))
    {S : Set P} (hs : IsCompact S) :
    ∀ᶠ x in 𝓝 (0 : E), ∀ z ∈ S, ‖L z x‖ ≤ 1 := by
  have hb := frechet_baire E
  let : CompactSpace S := isCompact_iff_compactSpace.mp hs
  have he : Equicontinuous (fun z : S ↦ fun x ↦ L z x) :=
    (PolynormableSpace.banach_steinhaus (𝓕 := fun z : S ↦ L z.val)
      (fun x ↦ (isCompact_range ((hc x).comp continuous_subtypeVal)).isVonNBounded ℂ)).equicontinuous
  have hu : {z : ℂ × ℂ | dist z.1 z.2 < 1} ∈ uniformity ℂ :=
    Metric.dist_mem_uniformity one_pos
  filter_upwards [he 0 _ hu] with x hx
  intro z hz
  have hz' : dist (L z 0) (L z x) < 1 := hx ⟨z,hz⟩
  simpa using hz'.le

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
