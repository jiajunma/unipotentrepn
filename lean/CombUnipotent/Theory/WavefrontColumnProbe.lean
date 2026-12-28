import CombUnipotent.Theory.WavefrontColumnIntegral

/-! # Each fixed scalar entry is a continuous linear form on the inducing representation -/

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

include hp hw hf hs in
omit [T2Space G] [ContinuousSMul ℂ E] [T2Space E] [SecondCountableTopology G]
    [LocallyCompactSpace G] in
theorem probe_fixed (h t : G) (L : E →L[ℂ] ℂ) :
    ∃ D : E →L[ℂ] ℂ, ∀ x v, Frechet.Represents dp (vector W f t x h) v →
      D x = L v := by
  have hs' : HasCompactSupport (fun p : P ↦ f (entry P h t p)) := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((entry_proper hp h t).isCompact_preimage hs.isCompact)
    exact fun _ hz ↦ subset_tsupport f hz
  have hc := hf.comp (entry_proper hp h t).continuous
  let D := probe dp (fun p ↦ L.comp (W p)) (fun x ↦ L.continuous.comp (hw x)) hc hs'
  refine ⟨D,fun x v hv ↦ ?_⟩
  rw [(hv L).2]
  change (∫ p, f (entry P h t p) * L (W p x) ∂dp) = _
  simp only [vector,map_smul,smul_eq_mul]

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
