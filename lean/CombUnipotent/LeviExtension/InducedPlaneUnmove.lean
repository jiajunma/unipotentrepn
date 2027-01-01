import CombUnipotent.LeviExtension.InducedPlaneMoveRange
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

/-- Left translation by the group element recovers the original plane. -/
theorem plane_image_inverse (r : J →* Matrix κ κ ℂ) (A : Matrix κ ι ℂ) (a : J) :
    (r a).mulVec '' planeRange (r a⁻¹ * A) = planeRange A := by
  rw [plane_image_move r A a a⁻¹, mul_inv_cancel, map_one, Matrix.one_mul]

end BMSZ.Theory.LeviExtension
