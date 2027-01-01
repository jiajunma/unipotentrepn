import CombUnipotent.LeviExtension.InducedFibreModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory BMSZ.Analysis.Cutoff BMSZ.Analysis.OpenCell.Compact
open scoped Classical ENNReal NNReal

variable {G H K Ω : Type} [Group G] [Group H] [Group K]
  [MeasurableSpace H] [MeasurableSpace K] [MeasurableMul H]
  [MeasurableMul₂ K] [MeasurableInv K]

/-- The fibre average is invariant under left translation by any fibre element. -/
theorem compact_fibre_left (j : H →* K) (hj : Measurable j) (ν : Measure H) [ν.IsMulLeftInvariant] (f : K → ℝ≥0∞) (hf : Measurable f) (a : H) (k : K) : compactFibreAverage j ν f (j a * k) = compactFibreAverage j ν f k := by
  simp only [compactFibreAverage]
  have hF : Measurable (fun h : H => f ((j h)⁻¹ * (j a * k))) :=
    hf.comp (hj.inv.mul_const (j a * k))
  have hmp := (measurePreserving_mul_left ν a).lintegral_comp hF
  rw [← hmp]
  refine lintegral_congr fun h => ?_
  simp only [map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

end BMSZ.Theory.LeviExtension
