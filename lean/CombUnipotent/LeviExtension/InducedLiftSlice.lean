import CombUnipotent.Analysis.OpenCellCompactIwasawaChange
import CombUnipotent.Theory.InducedUnitaryJacobian
import CombUnipotent.LeviExtension.InducedFibrePush
import CombUnipotent.LeviExtension.InducedFactorFull
import CombUnipotent.LeviExtension.InducedFactorValue

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory BMSZ.Analysis.Cutoff BMSZ.Analysis.OpenCell.Compact
open BMSZ.Theory.InducedUnitary
open scoped Classical NNReal ENNReal

variable {G Ω H : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  [Group H] [MeasurableSpace H] [MeasurableMul H]
  {Q K : Subgroup G} [MeasurableSpace K] [MeasurableMul₂ K] [MeasurableInv K]
  {p : G → Ω} {δ : G → ℝ≥0} {μ : Measure K}

/-- Uniqueness of the slice gives the full compact fibre equivariance. -/
theorem orbit_slice_equivariant (S : Set G) (hu : ∀ s ∈ S, ∀ t ∈ S, s⁻¹ * t ∈ K → s = t) (hi : ∀ h : K, (h : G) ∈ Q → ∀ s ∈ S, (h : G) * s * (h : G)⁻¹ ∈ S) (q : G → Q) (c : G → K) (hf : ∀ x, (q x : G) * (c x : G) = x) (hm : ∀ x, (q x : G) ∈ S) : ∀ h : K, (h : G) ∈ Q → ∀ x, c ((h : G) * x) = h * c x := by
  intro h hh x
  exact (flag_slice_left S hu hi (fun x => (q x : G)) c hm hf h hh x).2

end BMSZ.Theory.LeviExtension
