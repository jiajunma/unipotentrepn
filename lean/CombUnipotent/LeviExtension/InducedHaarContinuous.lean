import CombUnipotent.Analysis.OpenCellCompactIwasawaChange
import CombUnipotent.Theory.InducedUnitaryJacobian
import CombUnipotent.LeviExtension.InducedFactorUnique
import CombUnipotent.LeviExtension.InducedFactorChoose
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.Basic
import CombUnipotent.LeviExtension.InducedHaarChoice
import CombUnipotent.LeviExtension.InducedHaarSelector
import CombUnipotent.LeviExtension.InducedHaarParabolic

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory TopologicalSpace BMSZ.Analysis.OpenCell.Compact
open BMSZ.Analysis.OpenCell.Compact.Iwasawa BMSZ.Theory.InducedUnitary
open scoped Classical NNReal ENNReal

variable {G Ω : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  {Q K : Subgroup G} {p : G → Ω} {δ : G → ℝ≥0}

/-- A continuous pair chosen on the whole group. -/
theorem slice_continuous_pair [IsTopologicalGroup G] [CompactSpace K] (R : Flag Q p K.subtype δ) (S : Set G) (hu : ∀ s ∈ S, ∀ t ∈ S, s⁻¹ * t ∈ K → s = t) (hS : S ⊆ (Q : Set G)) (hs : IsClosed S) (hC : ∀ a : Q, ∃ s ∈ S, ∃ h : K, (h : G) ∈ Q ∧ s * (h : G) = (a : G)) : ∃ q : G → Q, ∃ c : G → K, (∀ x, (q x : G) * (c x : G) = x) ∧ (∀ x, (q x : G) ∈ S) ∧ Continuous q ∧ Continuous c := by
  obtain ⟨q, c, hf, hm⟩ := slice_subgroup_choice R S hS hC
  have hc : Continuous c := slice_compact_continuous S hu hs q c hf hm
  have hq : Continuous q := slice_parabolic_continuous q c hf hc
  exact ⟨q, c, hf, hm, hq, hc⟩

end BMSZ.Theory.LeviExtension
