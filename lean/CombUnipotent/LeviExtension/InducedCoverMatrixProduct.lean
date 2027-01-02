import CombUnipotent.LeviExtension.InducedCoverConnected
import CombUnipotent.LeviExtension.InducedCoverProduct
import CombUnipotent.LeviExtension.InducedCoverMatrixLine
import CombUnipotent.LeviExtension.InducedCoverZero
import CombUnipotent.LeviExtension.InducedCoverLaw
import CombUnipotent.LeviExtension.InducedCoverOrigin
import CombUnipotent.LeviExtension.InducedImageActionLeft
import CombUnipotent.LeviExtension.InducedCoverModel
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H M E W κ : Type} [Group H] [Monoid M] [AddCommGroup E] [Module ℝ E]
  [Fintype κ] [DecidableEq κ]

/-- The continuous power lift satisfies the real radical law upstairs. -/
theorem radical_power_chart_product [TopologicalSpace H] [IsTopologicalGroup H] (l : κ → ℤ) (hlev : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) (hx : ∀ x : X, radicalGrade l 1 x.val) (hz : ∀ z : Z, radicalGrade l 2 z.val) (ρ : H →* (Matrix κ κ ℂ)) [DiscreteTopology {z : H // ρ z = 1}] (d : ℕ) (hd : 0 < d) (hc : ∀ z, ρ z = 1 → ∀ g, Commute z g) (he : ∀ z, ρ z = 1 → z ^ d = 1) (s : X × Z → H) (hs : ∀ a, ρ (s a) = radicalChart X Z a) (hloc : ∀ a : X × Z, ∃ f : X × Z → H, ContinuousAt f a ∧ ∀ᶠ x in 𝓝 a, ρ (f x) = radicalChart X Z x) (a b : X × Z) : radicalPower s d (a.1 + b.1, a.2 + radicalCorrection X Z hp a.1 b.1 + b.2) = radicalPower s d a * radicalPower s d b := by
  letI : PreconnectedSpace (X × Z) := radical_power_coordinates_connected X Z
  refine radical_power_product ρ d hd hc he (radicalChart X Z)
    (radical_power_chart_zero X Z)
    (radical_power_chart_line l hlev X Z hp hx hz) s hs hloc
    (fun z : (X × Z) × (X × Z) =>
      (z.1.1 + z.2.1, z.1.2 + radicalCorrection X Z hp z.1.1 z.2.1 + z.2.2))
    (radical_power_law_continuous X Z hp)
    (radical_power_law_zero X Z hp) ?_ a b
  intro x y
  exact (radical_chart_action_left l hlev X Z hp hx hz x y).symm

end BMSZ.Theory.LeviExtension
