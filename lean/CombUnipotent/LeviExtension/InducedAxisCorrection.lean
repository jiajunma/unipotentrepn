import CombUnipotent.LeviExtension.InducedAxisBracket
import CombUnipotent.LeviExtension.InducedAxisModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Set
open scoped Classical

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- The correction transforms in grade two. -/
theorem levi_action_correction (d r : Matrix κ κ ℂ) (hr : r * d = 1) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) (A : (X × Z) →ₗ[ℝ] (X × Z)) (hA : (∀ a : X × Z, (A a).1.val = leviSandwich d r a.1.val ∧ (A a).2.val = leviSandwich d r a.2.val)) (a b : X × Z) : leviSandwich d r (radicalCorrection X Z hp a.1 b.1).val = (radicalCorrection X Z hp (A a).1 (A b).1).val := by
  change leviSandwich d r (radicalBracket a.1.val b.1.val) =
    radicalBracket (A a).1.val (A b).1.val
  rw [levi_action_bracket d r hr, ← (hA a).1, ← (hA b).1]

end BMSZ.Theory.LeviExtension
