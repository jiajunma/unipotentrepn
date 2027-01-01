import CombUnipotent.Analysis.OpenCellCompactIwasawaChange
import CombUnipotent.Theory.InducedUnitaryJacobian
import CombUnipotent.LeviExtension.InducedFactorUnique
import CombUnipotent.LeviExtension.InducedFactorChoose
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.Basic

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory TopologicalSpace BMSZ.Analysis.OpenCell.Compact
open BMSZ.Analysis.OpenCell.Compact.Iwasawa BMSZ.Theory.InducedUnitary
open scoped Classical NNReal ENNReal

variable {G Ω : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  {Q K : Subgroup G} {p : G → Ω} {δ : G → ℝ≥0}

/-- Choose both factors in the subgroups themselves. -/
theorem slice_subgroup_choice (R : Flag Q p K.subtype δ) (S : Set G) (hS : S ⊆ (Q : Set G)) (hC : ∀ a : Q, ∃ s ∈ S, ∃ h : K, (h : G) ∈ Q ∧ s * (h : G) = (a : G)) : ∃ q : G → Q, ∃ c : G → K, (∀ x, (q x : G) * (c x : G) = x) ∧ ∀ x, (q x : G) ∈ S := by
  rcases flag_slice_choose R S hC with ⟨a, c, ha, hac⟩
  refine ⟨fun x => ⟨a x, hS (ha x)⟩, c, ?_, ?_⟩
  · exact hac
  · exact ha

end BMSZ.Theory.LeviExtension
