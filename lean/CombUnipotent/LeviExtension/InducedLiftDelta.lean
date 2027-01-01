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

/-- The prescribed density is constant on a full compact fibre. -/
theorem orbit_lift_weight (R : OrbitModel Q p K.subtype δ μ) (j : H →* K)
    (hr : ∀ k : K, k ∈ j.range ↔ (k : G) ∈ Q) (g : G) (h : H) (k : K) :
    δ (((j h * k : K) : G) * g) = δ ((k : G) * g) := by
  have hw : δ (j h : G) = 1 := R.one (j h)
  change δ (((j h : G) * (k : G)) * g) = δ ((k : G) * g)
  rw [mul_assoc, R.covariant (j h : G) (orbit_lift_member j hr h) ((k : G) * g), hw, one_mul]

end BMSZ.Theory.LeviExtension
