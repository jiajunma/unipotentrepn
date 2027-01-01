import CombUnipotent.Analysis.OpenCellCompactIwasawaChange
import CombUnipotent.Theory.InducedUnitaryJacobian
import CombUnipotent.LeviExtension.InducedFibrePush
import CombUnipotent.LeviExtension.InducedFactorFull
import CombUnipotent.LeviExtension.InducedFactorValue
import CombUnipotent.LeviExtension.InducedLiftDelta

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory BMSZ.Analysis.Cutoff BMSZ.Analysis.OpenCell.Compact
open BMSZ.Theory.InducedUnitary
open scoped Classical NNReal ENNReal

variable {G Ω H : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  [Group H] [MeasurableSpace H] [MeasurableMul H]
  {Q K : Subgroup G} [MeasurableSpace K] [MeasurableMul₂ K] [MeasurableInv K]
  {p : G → Ω} {δ : G → ℝ≥0} {μ : Measure K}

/-- The density of the given change is invariant on the fibre. -/
theorem orbit_lift_density (R : OrbitModel Q p K.subtype δ μ) (j : H →* K) (hr : ∀ k : K, k ∈ j.range ↔ (k : G) ∈ Q) (g : G) (b : Change μ) (hb : ∀ k : K, p (b.move k : G) = p ((k : G) * g) ∧ b.jac k = (δ ((k : G) * g) : ℝ)) (h : H) (k : K) : ENNReal.ofReal (b.jac (j h * k)) = ENNReal.ofReal (b.jac k) := by
  rw [(hb (j h * k)).2, (hb k).2, orbit_lift_weight R j hr g h k]

end BMSZ.Theory.LeviExtension
