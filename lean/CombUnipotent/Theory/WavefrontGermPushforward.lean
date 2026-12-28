import CombUnipotent.Theory.WavefrontGermProper
import CombUnipotent.Theory.WavefrontGermFlagMeasure

/-! # Compact finiteness and positivity for quotient Haar measures -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Analysis.OpenCell.Compact Analysis.Positive
open MeasureTheory Filter Topology
open scoped Classical NNReal ENNReal

theorem map_haar {X H : Type} [TopologicalSpace X] [TopologicalSpace H]
    [MeasurableSpace X] [MeasurableSpace H] [BorelSpace X] [BorelSpace H]
    [T2Space H] [Group H] {a : X → H} (ha : IsProperMap a)
    (hs : Function.Surjective a) (μ : Measure X)
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (hl : (μ.map a).IsMulLeftInvariant) : (μ.map a).IsHaarMeasure := by
  have : IsFiniteMeasureOnCompacts (μ.map a) := by
    constructor
    intro C hC
    rw [Measure.map_apply ha.continuous.measurable hC.measurableSet]
    exact (ha.isCompact_preimage hC).measure_lt_top
  have : (μ.map a).IsOpenPosMeasure := by
    constructor
    intro U hU hne
    rw [Measure.map_apply ha.continuous.measurable hU.measurableSet]
    exact ((hU.preimage ha.continuous).measure_pos μ (hne.preimage hs)).ne'
  exact ⟨⟩

theorem proper_factor {G K : Type} [Group G] [Group K]
    [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace K] [CompactSpace K]
    {P : Subgroup G} {i : K →* G} (hp : IsClosed (P : Set G)) (hi : Continuous i) :
    IsProperMap (Iwasawa.factor P i) := by
  let e : G × K ≃ₜ G × K := {
    toFun z := (z.1*i z.2,z.2)
    invFun z := (z.1*(i z.2)⁻¹,z.2)
    left_inv z := Prod.ext (mul_inv_cancel_right _ _) rfl
    right_inv z := Prod.ext (inv_mul_cancel_right _ _) rfl
    continuous_toFun := (continuous_fst.mul (hi.comp continuous_snd)).prodMk continuous_snd
    continuous_invFun := (continuous_fst.mul (hi.comp continuous_snd).inv).prodMk continuous_snd }
  exact isProperMap_fst_of_compactSpace.comp (e.isProperMap.comp
    (hp.isClosedEmbedding_subtypeVal.prodMap IsClosedEmbedding.id).isProperMap)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
