import CombUnipotent.LeviExtension.InducedRadicalTest
import CombUnipotent.LeviExtension.InducedRadicalHaar
import CombUnipotent.Analysis.OpenCellCompactIwasawaFlag
import Mathlib.MeasureTheory.Group.ModularCharacter

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical ENNReal NNReal Topology

variable {J L N P : Type} [Group J] [MeasurableSpace J]
  [Group L] [MeasurableSpace L] [MeasurableMul₂ L]
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  [LocallyCompactSpace P] [MeasurableSpace P] [BorelSpace P]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [MeasurableSpace N] [BorelSpace N]

/-- Real absolute determinant as a finite nonnegative scalar. -/
def leviDetFactor (C : N ≃ₗ[ℝ] N) : ℝ≥0 :=
  Real.toNNReal |LinearMap.det C.toLinearMap|

/-- Positive half-density factor for the forward real determinant. -/
def leviHalfFactor (C : N ≃ₗ[ℝ] N) : ℝ :=
  Real.sqrt (leviDetFactor C : ℝ)

end BMSZ.Theory.LeviExtension
