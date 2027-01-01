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

/-- The image of the parametrization lies in the parabolic. -/
theorem orbit_lift_member (j : H →* K) (hr : ∀ k : K, k ∈ j.range ↔ (k : G) ∈ Q) (h : H) : (j h : G) ∈ Q := by
  exact (hr (j h)).mp ⟨h, rfl⟩

end BMSZ.Theory.LeviExtension
