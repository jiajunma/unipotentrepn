import CombUnipotent.LeviExtension.InducedAxisApply
import CombUnipotent.LeviExtension.InducedAxisPolynomial
import CombUnipotent.LeviExtension.InducedAxisModel
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Set
open scoped Classical

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- The linear coordinates give actual conjugation of the matrix chart. -/
theorem levi_action_chart (d r : Matrix κ κ ℂ) (hr : r * d = 1) (hd : d * r = 1) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (A : (X × Z) →ₗ[ℝ] (X × Z)) (hA : (∀ a : X × Z, (A a).1.val = leviSandwich d r a.1.val ∧ (A a).2.val = leviSandwich d r a.2.val)) (a : X × Z) : d * radicalChart X Z a * r = radicalChart X Z (A a) := by
  rw [← levi_action_apply d r (radicalChart X Z a)]
  unfold radicalChart
  rw [levi_action_polynomial d r hr hd]
  rw [(hA a).1, (hA a).2]

end BMSZ.Theory.LeviExtension
