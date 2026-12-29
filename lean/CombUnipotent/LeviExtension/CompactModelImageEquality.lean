import CombUnipotent.LeviExtension.CompactModelAverageTest

/-! # The whole compact intertwiner image -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open WavefrontRow.Incidence.Germs
open MeasureTheory
open scoped Classical

variable {G K S H E V : Type} [Group G] [Group K] [Group S] [Group H]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [SeparatingDual ℂ E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℂ E] [T2Space E] [AddCommGroup V] [Module ℂ V]
    {π : G →* (E →L[ℂ] E)} {T : K →* Module.End ℂ V}
    {θ : S → ℂ} {ι : G →* H} {η : S →* H} {i : K →* H}
open WavefrontRow.Incidence.Germs.Column Analysis.OpenCell
variable [TopologicalSpace H]
    [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G]
    [TopologicalSpace S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [FiniteDimensional ℂ V]
    {dk : Measure K} [IsFiniteMeasure dk] [dk.IsMulLeftInvariant]
    {dg : Measure G} [SigmaFinite dg] [IsLocallyFiniteMeasure dg]
    {ds : Measure S} [SigmaFinite ds] [IsLocallyFiniteMeasure ds]
    {W : Type} [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
    [PolynormableSpace ℂ W] [CompleteSpace W] [FirstCountableTopology W] [T2Space W]
    {R : K →* (W →L[ℂ] W)} {e : W →L[ℂ] E}

variable [dk.IsOpenPosMeasure] [dg.IsOpenPosMeasure] [ds.IsOpenPosMeasure]

include dk in
/-- The compact restriction is onto on each type. The two left
covariance laws and the scalar lift are both checked on the given
section space. Compact multiplicity is needed only on the smaller
group. -/
theorem typeImage_eq (h : compactTests H)
    (hr : ∀ w, Continuous fun k ↦ R k w) (ht : continuousTest T)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (hθ : Continuous θ) (hθ₁ : θ 1 = 1)
    (hq : IsProperMap (chartArgument i ι η))
    {L : Subgroup G} (hi : ∀ l : L, ∃ k, ι l = i k)
    (hx : Admissible L (action π))
    (he : ∀ g s k, ι g * η s = i k → ∀ w, e (R k w) = θ s • π g (e w))
    (ha : ∀ b : testFunctions H, ∃ a : E →ₗ[ℂ] W,
      ∀ k v (l : E →L[ℂ] ℂ), l (e (R k (a v))) =
        ∫ g, ∫ s, b.val (chartArgument i ι η (k,g,s)) * l (θ s • π g v) ∂ds ∂dg) :
    typeImage R T e = chartWeights i ι η θ π T := by
  have hle : typeImage R T e ≤ chartWeights i ι η θ π T := typeImage_le he
  apply le_antisymm hle
  have : FiniteDimensional ℂ (chartWeights i ι η θ π T) :=
    chartWeights_finite i ι hi hθ₁ hx
  have : FiniteDimensional ℂ (typeImage R T e) :=
    Submodule.finiteDimensional_of_le hle
  intro p hp
  refine image_of_scalar_tests (μ := dk.prod (dg.prod ds)) h hq (1,1,1)
    (by simp only [chartArgument,map_one,inv_one,one_mul]) _ coefficientSample
    coefficientSample_detects (chartFamily π θ T p) ?_ (chartFamily_fibre hp) ?_
  · intro l
    exact l.2.continuous.comp (chartFamily_continuous hπ hθ ht p l.1)
  · intro b
    obtain ⟨a,hb⟩ := ha b
    exact chart_average_test (dk := dk) hr ht hπ hθ hq b p a hb

end BMSZ.Theory.LeviExtension
