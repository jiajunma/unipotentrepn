import CombUnipotent.Analysis.SphericalRootsMaximum

/-! # Compact-kernel quotients, their Haar measures and compact averages -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]

/-- The identity, metaplectic double covers, and other compact extensions
all use the same downstairs radial functions. -/
structure Cover (G H : Type*) [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] where
  proj : G →* H
  cont : Continuous proj
  onto : Function.Surjective proj
  openMap : IsOpenMap proj
  compact : IsCompact (proj.ker : Set G)

namespace Cover

def identity (G : Type*) [Group G] [TopologicalSpace G] : Cover G G where
  proj := MonoidHom.id _
  cont := continuous_id
  onto := Function.surjective_id
  openMap := by intro U hu; change IsOpen (id '' U); rwa [Set.image_id]
  compact := by
    rw [MonoidHom.ker_id]
    exact isCompact_singleton

variable (L : Cover G H) (K : Subgroup H)

theorem compact_cont : Continuous (L.proj.subgroupComap K) :=
  (L.cont.comp continuous_subtypeVal).subtype_mk _

theorem compact_onto : Function.Surjective (L.proj.subgroupComap K) := by
  intro k
  obtain ⟨g,hg⟩ := L.onto k
  exact ⟨⟨g,show L.proj g ∈ K by rw [hg]; exact k.property⟩,Subtype.ext hg⟩

variable [IsTopologicalGroup G]

theorem proper : IsProperMap L.proj :=
  Polar.proper_quotient L.proj L.cont L.openMap L.onto L.compact

theorem compact_preimage [CompactSpace K] : CompactSpace (K.comap L.proj) :=
  isCompact_iff_compactSpace.mp (L.proper.isCompact_preimage
    (show IsCompact (K : Set H) from isCompact_iff_compactSpace.mpr inferInstance))

include L in
theorem local_compact [T2Space G] [LocallyCompactSpace H] : LocallyCompactSpace G := by
  have : WeaklyLocallyCompactSpace G := by
    constructor
    intro x
    obtain ⟨U,hU,hu⟩ := exists_compact_mem_nhds (L.proj x)
    exact ⟨_,L.proper.isCompact_preimage hU,L.cont.continuousAt.preimage_mem_nhds hu⟩
  infer_instance

variable [IsTopologicalGroup H] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace H] [BorelSpace H] (dg : Measure G) [dg.IsHaarMeasure]

theorem push : (dg.map L.proj).IsHaarMeasure := by
  refine isHaarMeasure_map dg L.proj L.cont L.onto ?_
  rw [hasBasis_cocompact.tendsto_right_iff]
  exact fun _ h ↦ (L.proper.isCompact_preimage h).compl_mem_cocompact

variable [SecondCountableTopology H]

theorem probability_map [CompactSpace K] : letI := L.compact_preimage K
    (probability (K.comap L.proj)).map (L.proj.subgroupComap K) = probability K := by
  have := L.compact_preimage K
  have : SecondCountableTopology K := Topology.IsInducing.subtypeVal.secondCountableTopology
  let μ := probability (K.comap L.proj)
  let π := L.proj.subgroupComap K
  have : (μ.map π).IsHaarMeasure := isHaarMeasure_map μ π (L.compact_cont K)
    (L.compact_onto K) (by rw [cocompact_eq_bot]; exact tendsto_bot)
  have he := isMulLeftInvariant_eq_smul (μ.map π) (probability K)
  have hz := congrArg (fun ν : Measure K ↦ ν Set.univ) he
  simp only [measure_univ,smul_apply,ENNReal.smul_def,smul_eq_mul,mul_one] at hz
  rw [ENNReal.coe_eq_one.mp hz.symm,one_smul] at he
  exact he

variable [T2Space G] [SecondCountableTopology G]

omit [SecondCountableTopology H] in
theorem right [LocallyCompactSpace H] [(dg.map L.proj).IsMulRightInvariant] :
    dg.IsMulRightInvariant := by
  have := L.local_compact
  have := L.push dg
  constructor
  intro g
  have he := isMulLeftInvariant_eq_smul (dg.map (· * g)) dg
  have hm := congrArg (Measure.map L.proj) he
  rw [Measure.map_map L.cont.measurable (measurable_mul_const g),
    show L.proj ∘ (· * g) = (· * L.proj g) ∘ L.proj from funext (fun y ↦ map_mul L.proj y g),
    ← Measure.map_map (measurable_mul_const _) L.cont.measurable,map_mul_right_eq_self,
    Measure.map_smul _ L.cont.measurable.aemeasurable] at hm
  obtain ⟨U,hU,hu⟩ := exists_compact_mem_nhds (1:H)
  have hn := congrArg (fun ν : Measure H ↦ ν U) hm
  simp only [smul_apply,ENNReal.smul_def] at hn
  have hr := (ENNReal.mul_left_inj (measure_pos_of_mem_nhds (dg.map L.proj) hu).ne'
    hU.measure_lt_top.ne).mp (hn.symm.trans (one_mul _).symm)
  rw [he,ENNReal.coe_eq_one.mp hr,one_smul]

end Cover
end BMSZ.Analysis.Positive.ClassicalRoots
