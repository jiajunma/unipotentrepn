import CombUnipotent.Analysis.OpenCellCompactOrbitAction

/-! # Constructing the open-orbit measure and section comparison for Lemma 7.6 -/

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
variable {G H X : Type*} [Group G] [Group H] [Group X]
  {a : G →* J} {b : H →* J} {m : G →* H} {j : X →* H}
variable {F V : Type*}
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {l : F →L[ℂ] C(K,ℂ)} {r : V →L[ℂ] C(K,ℂ)}
  {f : F → H → ℂ} {v : V → H → ℂ}

variable (L : Values P i b l f) (U : Values P i b r v) (R : OrbitModel P p i δ dk)
  (hδ : ∀ t ∈ P, L.scalar t * U.scalar t = (δ t : ℂ))
  {π : J →* (F →L[ℂ] F)} {σ : J →* (V →L[ℂ] V)}
include L U R hδ

variable (D : Double P δ a b m) [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup X] [IsTopologicalGroup J]
  (ha : Continuous a) (hb : Continuous b) (hj : Continuous j)
  (h : SmallStabilizer P a b j)
  [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω]
  [MeasurableSpace G] [MeasurableSpace X] [BorelSpace G] [BorelSpace X]
  [SecondCountableTopology G] [SigmaCompactSpace G] [CompactSpace X]
  [BorelSpace K] [SecondCountableTopology K]
  {ν : Measure X} {μ : Measure G}
  [ν.IsInvInvariant] [μ.IsInvInvariant] [ν.IsMulLeftInvariant] [μ.IsMulLeftInvariant]
  [IsFiniteMeasure ν] [SigmaFinite μ] [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]
  (ho : IsOpen (Set.range (p ∘ lift a b j)))
  (hf : ∀ᵐ k ∂dk, ∃ z, p (i k) = p (lift a b j z))
include D ha hb hj ho

omit [T2Space Ω] [BorelSpace K] [IsTopologicalGroup X] [SigmaCompactSpace G] [CompactSpace X] [SecondCountableTopology K]
  [ν.IsInvInvariant] [μ.IsInvInvariant] [ν.IsMulLeftInvariant] [μ.IsMulLeftInvariant]
  [IsFiniteMeasure ν] [SigmaFinite μ] [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] in
theorem Values.from_push
    (he : dk.map (p ∘ i) = ((ν.prod μ).withDensity
      fun z ↦ (δ (lift a b j z) : ℝ≥0∞)).map (p ∘ lift a b j)) :
    Nonempty (OpenOrbit Ω dk ν μ l r (restrict m j f) (restrict m j v)) := by
  have hl := lift_cont ha hb hj
  exact ⟨⟨p ∘ i,p ∘ lift a b j,δ ∘ lift a b j,R.projection.comp R.compact,R.onto,
    (R.projection.comp hl).measurable,ho,(R.multiplier.comp hl).measurable,
    fun _ ↦ R.positive _,he,L.fibre U R hδ,L.transition U R hδ D⟩⟩

include h hf

theorem Values.normalized
    (hn : (∫⁻ z, (δ (lift a b j z) : ℝ≥0∞) ∂ν.prod μ) = dk Set.univ) :
    Nonempty (OpenOrbit Ω dk ν μ l r (restrict m j f) (restrict m j v)) :=
  L.from_push U R hδ D ha hb hj ho (orbit_push R D ha hb hj h hf hn)

theorem Values.construct [SecondCountableTopology X] [WeaklyLocallyCompactSpace G]
    (ν : Measure X) (μ : Measure G)
    [ν.IsInvInvariant] [μ.IsInvInvariant] [ν.IsMulLeftInvariant] [μ.IsMulLeftInvariant]
    [IsFiniteMeasure ν] [SigmaFinite μ] [IsFiniteMeasureOnCompacts μ]
    [ν.IsOpenPosMeasure] [μ.IsOpenPosMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧
      Nonempty (OpenOrbit Ω dk (c • ν) μ l r (restrict m j f) (restrict m j v)) := by
  obtain ⟨c,hc,he⟩ := orbit_normalization R D ha hb hj h ν μ hf
  exact ⟨c,hc,L.from_push U R hδ D ha hb hj ho he⟩

end Compact
end BMSZ.Analysis.OpenCell
