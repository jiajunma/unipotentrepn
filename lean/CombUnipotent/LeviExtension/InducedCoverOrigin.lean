import CombUnipotent.LeviExtension.InducedCoverCancel
import CombUnipotent.LeviExtension.InducedCoverModel
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H M E W κ : Type} [Group H] [Monoid M] [AddCommGroup E] [Module ℝ E]
  [Fintype κ] [DecidableEq κ]

/-- The product in real coordinates fixes the origin. -/
theorem radical_power_law_zero (X Z : Submodule ℝ (Matrix κ κ ℂ))
    (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) :
    (fun z : (X × Z) × (X × Z) => (z.1.1 + z.2.1, z.1.2 + radicalCorrection X Z hp z.1.1 z.2.1 + z.2.2)) (0,0) = 0 := by
  have h : radicalCorrection X Z hp (0 : X) (0 : X) = 0 := by
    simpa using radical_power_proportional X Z hp (0 : X) 1 1
  simp [h]

end BMSZ.Theory.LeviExtension
