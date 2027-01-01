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

/-- Two prescribed lifts differ by a compact fibre element. -/
theorem orbit_lift_same (R : OrbitModel Q p K.subtype δ μ) (j : H →* K) (hr : ∀ k : K, k ∈ j.range ↔ (k : G) ∈ Q) (g : G) (T : K → K) (hp : ∀ k : K, p (T k : G) = p ((k : G) * g)) (L : K → K) (hl : ∀ k : K, p (L k : G) = p ((k : G) * g)) (k : K) : T k * (L k)⁻¹ ∈ j.range := by
  apply (hr _).mpr
  simpa using (R.quotient (T k : G) (L k : G)).mp ((hp k).trans (hl k).symm)

end BMSZ.Theory.LeviExtension
