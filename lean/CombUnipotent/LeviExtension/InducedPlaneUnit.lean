import CombUnipotent.LeviExtension.InducedPlaneGram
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

/-- The determinant of the Gram matrix is a unit. -/
theorem plane_gram_unit (A : Matrix κ ι ℂ) (ha : Function.Injective A.mulVec) : IsUnit (Aᴴ * A).det := by
  exact (Matrix.isUnit_iff_isUnit_det _).mp (plane_gram_positive A ha).isUnit

end BMSZ.Theory.LeviExtension
