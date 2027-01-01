import CombUnipotent.Analysis.OpenCellCompactIwasawaChange
import CombUnipotent.Theory.InducedUnitaryJacobian
import CombUnipotent.LeviExtension.InducedFactorUnique
import CombUnipotent.LeviExtension.InducedFactorChoose
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.Basic
import CombUnipotent.LeviExtension.InducedHaarContinuous
import CombUnipotent.LeviExtension.InducedHaarLift
import CombUnipotent.LeviExtension.InducedHaarHomeo

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory TopologicalSpace BMSZ.Analysis.OpenCell.Compact
open BMSZ.Analysis.OpenCell.Compact.Iwasawa BMSZ.Theory.InducedUnitary
open scoped Classical NNReal ENNReal

variable {G Ω : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  {Q K : Subgroup G} {p : G → Ω} {δ : G → ℝ≥0}

/-- Normalized decomposition from a closed stable slice and the parabolic modulus. -/
theorem closed_slice_normalized_decomposition [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G] [WeaklyLocallyCompactSpace G] [CompactSpace K] [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω] (R : Flag Q p K.subtype δ) (dq : Measure Q) [dq.IsMulLeftInvariant] [SFinite dq] [IsFiniteMeasureOnCompacts dq] [dq.IsOpenPosMeasure] (hd : Modulus δ dq) (μ : Measure K) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] (dg : Measure G) [dg.IsMulLeftInvariant] [dg.IsMulRightInvariant] [SFinite dg] [IsFiniteMeasureOnCompacts dg] [dg.IsOpenPosMeasure] (S : Set G) (hu : ∀ s ∈ S, ∀ t ∈ S, s⁻¹ * t ∈ K → s = t) (hi : ∀ h : K, (h : G) ∈ Q → ∀ s ∈ S, (h : G) * s * (h : G)⁻¹ ∈ S) (hS : S ⊆ (Q : Set G)) (hs : IsClosed S) (hC : ∀ a : Q, ∃ s ∈ S, ∃ h : K, (h : G) ∈ Q ∧ s * (h : G) = (a : G)) : ∃ D : Decomposition Q μ, (∀ x, (D.q x : G) ∈ S) ∧ Continuous D.q ∧ Continuous D.κ ∧ (∀ a : Q, D.δ a = (δ (a : G) : ℝ)) ∧ ∀ g : G, ∃ E : K ≃ₜ K, ∀ k : K, E k = D.κ ((k : G) * g) := by
  obtain ⟨q, c, hf, hm, hcq, hcc⟩ := slice_continuous_pair R S hu hS hs hC
  obtain ⟨⟨D, hq, hk, hw⟩, hb⟩ :=
    slice_haar_decomposition R dq hd μ dg S hu hi hS q c hf hm hcc
  refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hq] using hm
  · simpa only [hq] using hcq
  · simpa only [hk] using hcc
  · exact hw
  · intro g
    simpa only [hk] using slice_translation_homeomorphism c hcc g (hb g)

end BMSZ.Theory.LeviExtension
