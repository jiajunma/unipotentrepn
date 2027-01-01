import CombUnipotent.LeviExtension.InducedPlaneInjective
import CombUnipotent.LeviExtension.InducedPlaneMoveRange
import CombUnipotent.LeviExtension.InducedPlaneUnmove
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

/-- Two moving planes agree exactly when their relative element stabilizes the plane. -/
theorem plane_moving_stabilizer (r : J →* Matrix κ κ ℂ) (A : Matrix κ ι ℂ) (a : J) (b : J)  : planeRange (r a⁻¹ * A) = planeRange (r b⁻¹ * A) ↔ planeRange (r (a * b⁻¹) * A) = planeRange A := by
  have hinj : Function.Injective (Set.image (r a).mulVec) :=
    Set.image_injective.mpr (plane_group_injective r a)
  constructor
  · intro h
    have h' := congrArg (Set.image (r a).mulVec) h
    rw [plane_image_inverse r A a, plane_image_move r A a (b⁻¹)] at h'
    exact h'.symm
  · intro h
    apply hinj
    rw [plane_image_inverse r A a, plane_image_move r A a (b⁻¹)]
    exact h.symm

end BMSZ.Theory.LeviExtension
