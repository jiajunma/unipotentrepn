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

/-- Test a compact factor by membership in the slice. -/
theorem slice_graph_iff (S : Set G) (hu : ∀ s ∈ S, ∀ t ∈ S, s⁻¹ * t ∈ K → s = t) (q : G → Q) (c : G → K) (hf : ∀ x, (q x : G) * (c x : G) = x) (hm : ∀ x, (q x : G) ∈ S) (x : G) (k : K) : c x = k ↔ x * (k : G)⁻¹ ∈ S := by
  constructor
  · intro h
    subst k
    rw [slice_factor_value q c hf x]
    exact hm x
  · intro hx
    have e : (q x : G) * (c x : G) =
        (x * (k : G)⁻¹) * (k : G) := by
      rw [inv_mul_cancel_right]
      exact hf x
    exact (flag_slice_unique S hu (q x) (x * (k : G)⁻¹) (hm x) hx
      (c x) k e).2

end BMSZ.Theory.LeviExtension
