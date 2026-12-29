import CombUnipotent.Theory.WavefrontColumnJets
import CombUnipotent.Theory.WavefrontGermHaarTables

/-! # Fréchet-valued columns of a compactly supported convolution -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open MeasureTheory Filter Topology
open scoped Classical NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {P : Subgroup G} (hp : IsClosed (P : Set G))
    {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    [PolynormableSpace ℂ E] [ContinuousSMul ℂ E] [T2Space E] [CompleteSpace E]
    [FirstCountableTopology E]
    {W : P →* (E →L[ℂ] E)} (hw : ∀ x, Continuous (fun p ↦ W p x))
    {f : G → ℂ} (hf : Continuous f) (hs : HasCompactSupport f)

variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [LocallyCompactSpace G] (dp : Measure P) [dp.IsHaarMeasure]

def entry (P : Subgroup G) (h t : G) (p : P) := h⁻¹ * p.val * t

include hp in
omit [T2Space G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [LocallyCompactSpace G] in
theorem entry_proper (h t : G) : IsProperMap (entry P h t) :=
  (Homeomorph.mulRight t).isProperMap.comp ((Homeomorph.mulLeft h⁻¹).isProperMap.comp
    hp.isClosedEmbedding_subtypeVal.isProperMap)

def vector (W : P →* (E →L[ℂ] E)) (f : G → ℂ)
    (t : G) (x : E) (h : G) (p : P) := f (entry P h t p) • W p x

include hp hw hf hs in
omit [T2Space G] in
theorem exists_vector (t : G) (x : E) :
    ∃ φ : G → E, ∀ h, Frechet.Represents dp (vector W f t x h) (φ h) := by
  let : LocallyCompactSpace P := hp.locallyCompactSpace
  let : SecondCountableTopology P := inferInstanceAs (SecondCountableTopology (P : Set G))
  let : (uniformity E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have r (h : G) : Frechet.SummableIn dp (vector W f t x h) := by
    apply Frechet.SummableIn.of_compact
    · exact (hf.comp (entry_proper hp h t).continuous).smul (hw x)
    apply HasCompactSupport.of_support_subset_isCompact
      ((entry_proper hp h t).isCompact_preimage hs.isCompact)
    intro p hn
    apply subset_tsupport f
    intro he
    exact hn (by change f (entry P h t p) • W p x = 0; rw [he,zero_smul])
  exact ⟨_,fun h ↦ (r h).represents⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
