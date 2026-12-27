import CombUnipotent.Analysis.OpenCellInductionCutoff

/-!
# Continuity of the normalized cutoff

For a proper action, compactness of the support gives a local uniform
compact bound for the integration variable. No differentiability of
the normalized function is asserted in this topological argument.
-/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open MeasureTheory Filter
open scoped Topology Classical

variable {G Y : Type*} [MeasurableSpace G] {μ : Measure G}
  [TopologicalSpace G] [T2Space G] [OpensMeasurableSpace G] [IsFiniteMeasureOnCompacts μ]
  [TopologicalSpace Y] [WeaklyLocallyCompactSpace Y] [FirstCountableTopology Y]
  {a : G → Y → Y} {b : Y → ℝ}

theorem volume_continuous
    (ha : IsProperMap (fun z : G × Y ↦ (a z.1 z.2,z.2)))
    (hb : Continuous b) (hs : HasCompactSupport b) : Continuous (volumeAt μ a b) := by
  rw [continuous_iff_continuousAt]
  intro y
  obtain ⟨K,hK,hy⟩ := exists_compact_mem_nhds y
  let L := Prod.fst '' ((fun z : G × Y ↦ (a z.1 z.2,z.2)) ⁻¹' (tsupport b ×ˢ K))
  have hL : IsCompact L := (ha.isCompact_preimage (hs.prod hK)).image continuous_fst
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hb
  have h : Continuous (fun z : G × Y ↦ b (a z.1 z.2)) :=
    hb.comp (continuous_fst.comp ha.continuous)
  apply tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (F := fun x g ↦ b (a g x)) (f := fun g ↦ b (a g y)) (L.indicator (fun _ ↦ C))
  · exact Eventually.of_forall fun x ↦
      (h.comp (continuous_id.prodMk continuous_const)).stronglyMeasurable.aestronglyMeasurable
  · filter_upwards [hy] with x hx
    filter_upwards with g
    by_cases hg : g ∈ L
    · rw [Set.indicator_of_mem hg]
      exact hC _
    · have hz : b (a g x) = 0 := by
        by_contra hn
        exact hg ⟨(g,x),⟨subset_tsupport b hn,hx⟩,rfl⟩
      simp [Set.indicator_of_notMem hg,hz]
  · exact (integrable_indicator_iff hL.measurableSet).mpr (integrableOn_const hL.measure_lt_top.ne)
  · exact Eventually.of_forall fun g ↦
      (h.comp (continuous_const.prodMk continuous_id)).tendsto y

theorem cutoff_continuous
    (ha : IsProperMap (fun z : G × Y ↦ (a z.1 z.2,z.2)))
    (hb : Continuous b) (hs : HasCompactSupport b) (hp : ∀ y, 0 < volumeAt μ a b y) :
    Continuous (cutoff μ a b) :=
  hb.div (volume_continuous ha hb hs) (fun y ↦ (hp y).ne')

end BMSZ.Analysis.OpenCell.Induction
