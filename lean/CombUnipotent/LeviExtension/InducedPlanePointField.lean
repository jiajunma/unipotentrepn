import CombUnipotent.LeviExtension.InducedPlaneTupleField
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

/-- The corestriction to the actual image is continuous. -/
theorem plane_flag_continuous (r : J →* Matrix κ κ ℂ) (E : ∀ j, Matrix κ (β j) ℂ)
    (he : ∀ j, Function.Injective (E j).mulVec) (hr : Continuous r) :
    Continuous (movingFlagPoint r E) := by
  exact (plane_tuple_continuous r E he hr).rangeFactorization

end BMSZ.Theory.LeviExtension
