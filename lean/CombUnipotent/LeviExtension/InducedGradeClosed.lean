import CombUnipotent.LeviExtension.InducedGradeReal
import CombUnipotent.LeviExtension.InducedGradeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The correction lands in the specified corner subspace. -/
theorem radical_slice_correction (l : κ → ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hc : ∀ a b, C (a * b) = C a * C b) (hs : ∀ a b, s (a * b) = s b * s a) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hx : ∀ x : X, radicalSlice l 1 C s x.val) (hz : ∀ z, radicalSlice l 2 C s z → z ∈ Z) : ∀ x y : X, radicalBracket x.val y.val ∈ Z := by
  intro x y
  exact hz _ (radical_slice_bracket l C s hc hs x.val y.val (hx x) (hx y))

end BMSZ.Theory.LeviExtension
