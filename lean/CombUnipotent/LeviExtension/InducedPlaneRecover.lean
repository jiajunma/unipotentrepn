import CombUnipotent.LeviExtension.InducedPlaneCompare
import CombUnipotent.LeviExtension.InducedPlaneRange
import CombUnipotent.LeviExtension.InducedPlaneModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix Set BMSZ.Analysis.OpenCell.Compact
open scoped Classical ComplexOrder Topology NNReal

variable {κ ι ξ J K τ : Type} [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
  [Group K] [TopologicalSpace K]
  {β : τ → Type} [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)]

/-- Equality of Gram projections detects equality of the two column ranges. -/
theorem plane_project_eq_iff (A : Matrix κ ι ℂ) (ha : Function.Injective A.mulVec) (B : Matrix κ ξ ℂ) (hb : Function.Injective B.mulVec)  : planeProject A = planeProject B ↔ planeRange A = planeRange B := by
  constructor
  · intro h
    rw [← plane_project_range A ha, ← plane_project_range B hb, h]
  · intro h
    exact plane_project_eq A ha B hb h

end BMSZ.Theory.LeviExtension
