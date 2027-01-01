import CombUnipotent.LeviExtension.InducedPlaneProduct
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

/-- Acting on a moving plane yields the product on the left. -/
theorem plane_image_move (r : J →* Matrix κ κ ℂ) (A : Matrix κ ι ℂ) (a : J) (b : J) : (r a).mulVec '' planeRange (r b * A) = planeRange (r (a * b) * A) := by
  rw [← plane_range_product, ← Matrix.mul_assoc, ← map_mul]

end BMSZ.Theory.LeviExtension
