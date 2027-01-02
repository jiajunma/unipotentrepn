import CombUnipotent.LeviExtension.InducedCoverCancel
import CombUnipotent.LeviExtension.InducedImageActionLeft
import CombUnipotent.LeviExtension.InducedCoverModel
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H M E W κ : Type} [Group H] [Monoid M] [AddCommGroup E] [Module ℝ E]
  [Fintype κ] [DecidableEq κ]

/-- The real chart has the one-parameter identity on every line. -/
theorem radical_power_chart_line (l : κ → ℤ) (hlev : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) (hx : ∀ x : X, radicalGrade l 1 x.val) (hz : ∀ z : Z, radicalGrade l 2 z.val) (a : X × Z) (r t : ℝ) : radicalChart X Z (r • a) * radicalChart X Z (t • a) = radicalChart X Z ((r + t) • a) := by
  rw [radical_chart_action_left l hlev X Z hp hx hz (r • a) (t • a)]
  apply congrArg (radicalChart X Z)
  apply Prod.ext
  · change r • a.1 + t • a.1 = (r + t) • a.1
    exact (add_smul r t a.1).symm
  · change r • a.2 + radicalCorrection X Z hp (r • a.1) (t • a.1) + t • a.2 = (r + t) • a.2
    rw [radical_power_proportional X Z hp a.1 r t, add_zero, add_smul]

end BMSZ.Theory.LeviExtension
