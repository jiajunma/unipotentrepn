import CombUnipotent.LeviExtension.InducedCoverModel
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H M E W κ : Type} [Group H] [Monoid M] [AddCommGroup E] [Module ℝ E]
  [Fintype κ] [DecidableEq κ]

/-- The coordinate space is preconnected. -/
theorem radical_power_coordinates_connected (X Z : Submodule ℝ (Matrix κ κ ℂ)) :
    PreconnectedSpace (X × Z) := by
  letI : PathConnectedSpace (X × Z) := IsTopologicalAddGroup.pathConnectedSpace
  infer_instance

end BMSZ.Theory.LeviExtension
