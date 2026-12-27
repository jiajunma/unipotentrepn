import CombUnipotent.Analysis.OpenCellCompactOrbitMass

/-! # Measurable descent of the open-orbit multiplier -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
variable {Ω T : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω]
  [TopologicalSpace T] {p : T → Ω} {f : T → ℝ≥0}

theorem cell_weight [SigmaCompactSpace T] (hp : Continuous p) (hf : Continuous f)
    (h : Function.FactorsThrough f p) :
    ∃ w : Ω → ℝ≥0, Measurable w ∧ ∀ z, w (p z) = f z := by
  let w := Function.extend p f (fun _ ↦ 0)
  have e (z) : w (p z) = f z := h.extend_apply _ z
  refine ⟨w,measurable_of_Ici (fun r ↦ ?_),e⟩
  by_cases hr : r = 0
  · subst r
    simpa only [show Set.Ici (0 : ℝ≥0) = Set.univ by ext; simp,Set.preimage_univ]
      using (MeasurableSet.univ : MeasurableSet (Set.univ : Set Ω))
  have he : w ⁻¹' Set.Ici r = p '' (f ⁻¹' Set.Ici r) := by
    ext x
    constructor
    · intro hx
      by_cases h : ∃ z, p z = x
      · obtain ⟨z,rfl⟩ := h
        exact ⟨z,by simpa only [Set.mem_preimage,e] using hx,rfl⟩
      · have hm : r ≤ w x := hx
        rw [show w x = 0 from Function.extend_apply' _ _ _ h] at hm
        exact False.elim (hr (le_antisymm hm bot_le))
    · rintro ⟨z,hz,rfl⟩
      simpa only [Set.mem_preimage,e] using hz
  obtain ⟨C,hC,h'⟩ := (isSigmaCompact_univ : IsSigmaCompact (Set.univ : Set T))
  rw [he,← Set.univ_inter (f ⁻¹' Set.Ici r),← h',Set.iUnion_inter,Set.image_iUnion]
  exact MeasurableSet.iUnion fun n ↦
    (((hC n).inter_right (isClosed_Ici.preimage hf)).image hp).measurableSet

theorem cell_patch [MeasurableSpace T] [Nonempty T] [WeaklyLocallyCompactSpace T]
    (dz : Measure T) [dz.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts dz]
    (hp : Continuous p)
    (h : ∀ C : Set T, IsCompact C → ∃ D : Set T, IsCompact D ∧ p ⁻¹' (p '' C) ⊆ D) :
    ∃ D : Set Ω, MeasurableSet D ∧ dz (p ⁻¹' D) ≠ 0 ∧ dz (p ⁻¹' D) ≠ ⊤ := by
  let x := Classical.arbitrary T
  obtain ⟨C,hC,hx⟩ := exists_compact_mem_nhds x
  obtain ⟨D,hD,he⟩ := h C hC
  refine ⟨p '' C,(hC.image hp).measurableSet,?_,(lt_of_le_of_lt (measure_mono he)
    hD.measure_lt_top).ne⟩
  exact ((isOpen_interior.measure_pos dz ⟨x,mem_interior_iff_mem_nhds.mpr hx⟩).trans_le
    (measure_mono (interior_subset.trans (Set.subset_preimage_image p C)))).ne'

end Compact
end BMSZ.Analysis.OpenCell
