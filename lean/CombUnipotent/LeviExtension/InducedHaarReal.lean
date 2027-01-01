import CombUnipotent.Analysis.OpenCellCompactIwasawaChange
import CombUnipotent.Theory.InducedUnitaryJacobian
import CombUnipotent.LeviExtension.InducedFactorUnique
import CombUnipotent.LeviExtension.InducedFactorChoose
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.Basic

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory TopologicalSpace BMSZ.Analysis.OpenCell.Compact
open BMSZ.Analysis.OpenCell.Compact.Iwasawa BMSZ.Theory.InducedUnitary
open scoped Classical NNReal ENNReal

variable {G Ω : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  {Q K : Subgroup G} {p : G → Ω} {δ : G → ℝ≥0}

/-- The normalized compact integral with the given multiplier. -/
theorem closed_slice_integral [MeasurableSpace G] [BorelSpace G] (μ : Measure K) (D : Decomposition Q μ) (hw : ∀ a : Q, D.δ a = (δ (a : G) : ℝ)) (g : G) (f : K → ℝ) (hf : Continuous f) : (∫ k : K, (δ (D.q ((k : G) * g) : G) : ℝ) * f (D.κ ((k : G) * g)) ∂μ) = ∫ k, f k ∂μ := by
  simpa only [hw] using D.jac g f hf

end BMSZ.Theory.LeviExtension
