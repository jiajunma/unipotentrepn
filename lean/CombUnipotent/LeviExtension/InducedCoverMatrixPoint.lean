import CombUnipotent.LeviExtension.InducedCoverZero
import CombUnipotent.LeviExtension.InducedCoverMatrixLine
import CombUnipotent.LeviExtension.InducedCoverProject
import CombUnipotent.LeviExtension.InducedCoverModel
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H M E W κ : Type} [Group H] [Monoid M] [AddCommGroup E] [Module ℝ E]
  [Fintype κ] [DecidableEq κ]

/-- The projected lift gives back the real matrix chart. -/
theorem radical_power_chart_project (l : κ → ℤ) (hlev : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) (hx : ∀ x : X, radicalGrade l 1 x.val) (hz : ∀ z : Z, radicalGrade l 2 z.val) (ρ : H →* (Matrix κ κ ℂ)) (d : ℕ) (hd : 0 < d) (s : X × Z → H) (hs : ∀ a, ρ (s a) = radicalChart X Z a) (a : X × Z) : ρ (radicalPower s d a) = radicalChart X Z a := by
  exact radical_power_project ρ d hd (radicalChart X Z)
    (radical_power_chart_zero X Z)
    (radical_power_chart_line l hlev X Z hp hx hz) s hs a

end BMSZ.Theory.LeviExtension
