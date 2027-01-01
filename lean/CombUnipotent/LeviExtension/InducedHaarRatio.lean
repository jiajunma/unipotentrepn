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

/-- The ratio of a group element and its compact factor. -/
theorem slice_factor_value (q : G → Q) (c : G → K) (hf : ∀ x, (q x : G) * (c x : G) = x) (x : G) : x * (c x : G)⁻¹ = (q x : G) := by
  calc
    x * (c x : G)⁻¹ = ((q x : G) * (c x : G)) * (c x : G)⁻¹ :=
      congrArg (fun z : G => z * (c x : G)⁻¹) (hf x).symm
    _ = (q x : G) := mul_inv_cancel_right _ _

end BMSZ.Theory.LeviExtension
