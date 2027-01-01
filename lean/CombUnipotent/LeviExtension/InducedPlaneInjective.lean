import CombUnipotent.LeviExtension.InducedPlaneCancel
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

/-- Every group element acts injectively on ambient columns. -/
theorem plane_group_injective (r : J →* Matrix κ κ ℂ) (a : J) :
    Function.Injective (r a).mulVec := by
  intro x y h
  have h' := congrArg (r a⁻¹).mulVec h
  rw [plane_group_cancel r a x, plane_group_cancel r a y] at h'
  exact h'

end BMSZ.Theory.LeviExtension
