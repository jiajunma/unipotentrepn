import CombUnipotent.LeviExtension.InducedFibreLeft
import CombUnipotent.LeviExtension.InducedFibreModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory BMSZ.Analysis.Cutoff BMSZ.Analysis.OpenCell.Compact
open scoped Classical ENNReal NNReal

variable {G H K Ω : Type} [Group G] [Group H] [Group K]
  [MeasurableSpace H] [MeasurableSpace K] [MeasurableMul H]
  [MeasurableMul₂ K] [MeasurableInv K]

/-- The average takes equal values on the same fibre. -/
theorem compact_fibre_same (j : H →* K) (hj : Measurable j) (ν : Measure H) [ν.IsMulLeftInvariant] (f : K → ℝ≥0∞) (hf : Measurable f) (u v : K) (h : u * v⁻¹ ∈ j.range) : compactFibreAverage j ν f u = compactFibreAverage j ν f v := by
  rcases h with ⟨a, ha⟩
  have hleft := compact_fibre_left j hj ν f hf a v
  rw [ha] at hleft
  simpa using hleft

end BMSZ.Theory.LeviExtension
