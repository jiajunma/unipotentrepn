import CombUnipotent.Analysis.OpenCellCompactIwasawaChange
import CombUnipotent.Theory.InducedUnitaryJacobian
import CombUnipotent.LeviExtension.InducedFactorUnique
import CombUnipotent.LeviExtension.InducedFactorChoose
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.Basic
import CombUnipotent.LeviExtension.InducedHaarRatio

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory TopologicalSpace BMSZ.Analysis.OpenCell.Compact
open BMSZ.Analysis.OpenCell.Compact.Iwasawa BMSZ.Theory.InducedUnitary
open scoped Classical NNReal ENNReal

variable {G Ω : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  {Q K : Subgroup G} {p : G → Ω} {δ : G → ℝ≥0}

/-- Continuity of the parabolic selector. -/
theorem slice_parabolic_continuous [IsTopologicalGroup G] (q : G → Q) (c : G → K) (hf : ∀ x, (q x : G) * (c x : G) = x) (h : Continuous c) : Continuous q := by
  have hqc : Continuous (fun x : G => (q x : G)) := by
    have heq : (fun x : G => (q x : G)) = fun x : G => x * (c x : G)⁻¹ := by
      funext x
      exact (slice_factor_value q c hf x).symm
    rw [heq]
    exact continuous_id.mul (continuous_subtype_val.comp h).inv
  exact continuous_induced_rng.mpr hqc

end BMSZ.Theory.LeviExtension
