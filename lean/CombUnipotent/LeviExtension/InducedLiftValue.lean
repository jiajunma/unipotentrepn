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

/-- The multiplier on the prescribed parabolic component. -/
theorem orbit_factor_modulus (R : OrbitModel Q p K.subtype δ μ) (q : G → Q) (c : G → K) (hf : ∀ x, (q x : G) * (c x : G) = x) (x : G) : δ (q x : G) = δ x := by
  have hw : δ (c x : G) = 1 := R.one (c x)
  have h := R.covariant (q x : G) (q x).2 (c x : G)
  rw [hf x, hw, mul_one] at h
  exact h.symm

end BMSZ.Theory.LeviExtension
