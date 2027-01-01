import CombUnipotent.Analysis.OpenCellCompactIwasawaChange
import CombUnipotent.Theory.InducedUnitaryJacobian
import CombUnipotent.LeviExtension.InducedFibrePush
import CombUnipotent.LeviExtension.InducedFactorFull
import CombUnipotent.LeviExtension.InducedFactorValue
import CombUnipotent.LeviExtension.InducedLiftMember

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory BMSZ.Analysis.Cutoff BMSZ.Analysis.OpenCell.Compact
open BMSZ.Theory.InducedUnitary
open scoped Classical NNReal ENNReal

variable {G Ω H : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  [Group H] [MeasurableSpace H] [MeasurableMul H]
  {Q K : Subgroup G} [MeasurableSpace K] [MeasurableMul₂ K] [MeasurableInv K]
  {p : G → Ω} {δ : G → ℝ≥0} {μ : Measure K}

/-- The translated compact factor commutes with fibre translations. -/
theorem orbit_factor_equivariance (j : H →* K) (hr : ∀ k : K, k ∈ j.range ↔ (k : G) ∈ Q) (c : G → K) (hl : ∀ h : K, (h : G) ∈ Q → ∀ x, c ((h : G) * x) = h * c x) (g : G) (h : H) (k : K) : c (((j h * k : K) : G) * g) = j h * c ((k : G) * g) := by
  rw [Subgroup.coe_mul, mul_assoc]
  exact hl (j h) (orbit_lift_member j hr h) ((k : G) * g)

end BMSZ.Theory.LeviExtension
