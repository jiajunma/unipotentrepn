import CombUnipotent.LeviExtension.InducedPlaneInjective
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

/-- The inverse action carries each independent frame to an independent frame. -/
theorem plane_moving_injective (r : J →* Matrix κ κ ℂ) (A : Matrix κ ι ℂ) (ha : Function.Injective A.mulVec) (a : J) :
    Function.Injective (r a⁻¹ * A).mulVec := by
  intro x y h
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h
  exact ha (plane_group_injective r a⁻¹ h)

end BMSZ.Theory.LeviExtension
