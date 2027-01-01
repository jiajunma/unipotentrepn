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

/-- The column range of a product is the image of the range. -/
theorem plane_range_product (F : Matrix κ κ ℂ) (A : Matrix κ ι ℂ) : planeRange (F * A) = F.mulVec '' planeRange A := by
  unfold planeRange
  rw [← Set.range_comp]
  congr 1
  funext v
  simp only [Function.comp_apply, Matrix.mulVec_mulVec]

end BMSZ.Theory.LeviExtension
