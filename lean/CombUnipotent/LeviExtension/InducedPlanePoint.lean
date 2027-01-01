import CombUnipotent.LeviExtension.InducedPlaneTuple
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

/-- The same quotient condition holds in the exact image of the compact flag. -/
theorem plane_flag_quotient (r : J →* Matrix κ κ ℂ) (E : ∀ j, Matrix κ (β j) ℂ) (he : ∀ j, Function.Injective (E j).mulVec) (P : Subgroup J) (hp : ∀ g, g ∈ P ↔ ∀ j, planeRange (r g * E j) = planeRange (E j)) (a : J) (b : J) :
    movingFlagPoint r E a = movingFlagPoint r E b ↔ a * b⁻¹ ∈ P := by
  constructor
  · intro h
    exact (plane_tuple_quotient r E he P hp a b).mp (congrArg Subtype.val h)
  · intro h
    apply Subtype.ext
    exact (plane_tuple_quotient r E he P hp a b).mpr h

end BMSZ.Theory.LeviExtension
