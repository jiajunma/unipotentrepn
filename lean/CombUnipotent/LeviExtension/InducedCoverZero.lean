import CombUnipotent.LeviExtension.InducedCoverModel
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H M E W κ : Type} [Group H] [Monoid M] [AddCommGroup E] [Module ℝ E]
  [Fintype κ] [DecidableEq κ]

/-- The radical chart starts at one. -/
theorem radical_power_chart_zero (X Z : Submodule ℝ (Matrix κ κ ℂ)) : radicalChart X Z 0 = 1 := by
  change radicalMatrix 0 0 = 1
  exact radical_matrix_zero κ

end BMSZ.Theory.LeviExtension
