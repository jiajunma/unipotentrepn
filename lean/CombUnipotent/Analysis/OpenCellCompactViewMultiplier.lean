import CombUnipotent.Analysis.OpenCellCompactViewChange

/-! # The parabolic multiplier on the canonical compact lift -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
variable {J K Ω : Type*} [Group J] [Group K] [TopologicalSpace J] [TopologicalSpace K]
  [TopologicalSpace Ω] [MeasurableSpace K]
  {P : Subgroup J} {p : J → Ω} {i : K →* J} {δ : J → ℝ≥0} {dk : Measure K}

namespace Shift
variable [MeasurableSpace J] (b : Shift P i dk)
  [IsTopologicalGroup J] [BorelSpace J] [SecondCountableTopology J]
  [BorelSpace K] (hi : Continuous i)
  {c : P →* ℂ} (hc : Continuous c)

def factor (g : J) (k : K) : P :=
  ⟨i k * g * (i ((b.action g).move k))⁻¹,b.relation g k⟩

omit [TopologicalSpace J] [TopologicalSpace K] in
theorem factorization (g k) : (b.factor g k : J) * i ((b.action g).move k) = i k * g :=
  inv_mul_cancel_right _ _

include hi hc in
theorem measurable :
    Measurable (fun x : J × K ↦ c (b.factor x.1 x.2)) := by
  apply hc.measurable.comp
  exact ((((hi.measurable.comp measurable_snd).mul measurable_fst).mul
    (hi.measurable.comp b.meas).inv).subtype_mk)

variable [CompactSpace K] [IsFiniteMeasure dk]
include hi hc in
theorem integrable (hP : IsClosed (P : Set J)) (g : J) : Integrable (fun k ↦ c (b.factor g k)) dk := by
  have hm : Measurable (fun k ↦ c (b.factor g k)) :=
    (b.measurable hi hc).comp (measurable_const.prodMk measurable_id)
  let T := fun x : K × K ↦ i x.1*g*(i x.2)⁻¹
  have ht : Continuous T := ((hi.comp continuous_fst).mul continuous_const).mul
    (hi.comp continuous_snd).inv
  have hu : IsCompact ((Subtype.val : P → J) ⁻¹' Set.range T) :=
    (Topology.IsClosedEmbedding.subtypeVal hP).isProperMap.isCompact_preimage (isCompact_range ht)
  obtain ⟨l,hl⟩ := hu.bddAbove_image hc.norm.continuousOn
  apply (integrable_const l).mono' hm.aestronglyMeasurable
  exact Eventually.of_forall (fun k ↦ hl (Set.mem_image_of_mem _ (x := b.factor g k)
    (show (b.factor g k : J) ∈ Set.range T from ⟨(k,(b.action g).move k),rfl⟩)))

end Shift

end Compact
end BMSZ.Analysis.OpenCell
