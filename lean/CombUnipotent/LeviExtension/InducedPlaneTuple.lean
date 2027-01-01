import CombUnipotent.LeviExtension.InducedPlaneCoordinate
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

/-- Equality of the full tuple is membership of the relative element in the full stabilizer. -/
theorem plane_tuple_quotient (r : J →* Matrix κ κ ℂ) (E : ∀ j, Matrix κ (β j) ℂ) (he : ∀ j, Function.Injective (E j).mulVec) (P : Subgroup J) (hp : ∀ g, g ∈ P ↔ ∀ j, planeRange (r g * E j) = planeRange (E j)) (a : J) (b : J)  : movingPlanes r E a = movingPlanes r E b ↔ a * b⁻¹ ∈ P := by
  rw [hp (a * b⁻¹)]
  constructor
  · intro h j
    exact (plane_moving_coordinate r (E j) (he j) a b).mp (congrFun h j)
  · intro h
    funext j
    exact (plane_moving_coordinate r (E j) (he j) a b).mpr (h j)

end BMSZ.Theory.LeviExtension
