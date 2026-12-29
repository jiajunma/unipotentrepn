import CombUnipotent.LeviExtension.CompactModelImageTest
import CombUnipotent.LeviExtension.CompactModelFamily
import CombUnipotent.Analysis.OpenCell

/-! # The projected scalar integral on the three groups -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open WavefrontRow.Incidence.Germs
open MeasureTheory
open scoped Classical

variable {G K S H E V : Type} [Group G] [Group K] [Group S] [Group H]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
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

omit [T2Space E] in
/-- The actual compact projection gives a point of the evaluation
image. Its scalar tests are the three Haar integrals, with the same
order of factors as in the open-cell action. -/
theorem chart_average_test
    (hr : ∀ w, Continuous fun k ↦ R k w) (ht : continuousTest T)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (hθ : Continuous θ)
    (hq : IsProperMap (chartArgument i ι η))
    (b : testFunctions H) (p : V →ₗ[ℂ] E)
    (a : E →ₗ[ℂ] W)
    (ha : ∀ k v (L : E →L[ℂ] ℂ), L (e (R k (a v))) =
      ∫ g, ∫ s, b.val (chartArgument i ι η (k,g,s)) * L (θ s • π g v) ∂ds ∂dg) :
    ∃ p' ∈ typeImage R T e, ∀ l : V × (E →L[ℂ] ℂ),
      coefficientSample l p' = ∫ x, b.val (chartArgument i ι η x) *
        coefficientSample l (chartFamily π θ T p x) ∂dk.prod (dg.prod ds) := by
  obtain ⟨m,hm,he⟩ := project_intertwiner R T (a.comp p) hr ht dk
  refine ⟨e.toLinearMap.comp m,⟨m,hm,fun _ ↦ rfl⟩,?_⟩
  rintro ⟨v,L⟩
  let f (x : K × G × S) := b.val (chartArgument i ι η x) * L (chartFamily π θ T p x v)
  have hc : Continuous f :=
    (b.prop.2.continuous.comp hq.continuous).mul
      (L.continuous.comp (chartFamily_continuous hπ hθ ht p v))
  have hi : Integrable f (dk.prod (dg.prod ds)) :=
    hc.integrable_of_hasCompactSupport (chart_proper_test hq b.prop.1 _)
  change (L.comp e) (m v) = ∫ x, f x ∂dk.prod (dg.prod ds)
  rw [(he v (L.comp e)).2,three hi]
  apply integral_congr_ae
  filter_upwards with k
  exact ha k (p (T k⁻¹ v)) L

end BMSZ.Theory.LeviExtension
