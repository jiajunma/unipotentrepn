import CombUnipotent.LeviExtension.InducedAxisCorrection
import CombUnipotent.LeviExtension.InducedAxisModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Set
open scoped Classical

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- The actual coordinate law is preserved by the product action. -/
theorem levi_action_law (d r : Matrix κ κ ℂ) (hr : r * d = 1) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) (A : (X × Z) →ₗ[ℝ] (X × Z)) (hA : (∀ a : X × Z, (A a).1.val = leviSandwich d r a.1.val ∧ (A a).2.val = leviSandwich d r a.2.val)) (a b : X × Z) : A (a.1 + b.1, a.2 + radicalCorrection X Z hp a.1 b.1 + b.2) = ((A a).1 + (A b).1, (A a).2 + radicalCorrection X Z hp (A a).1 (A b).1 + (A b).2) := by
  apply Prod.ext
  · apply Subtype.ext
    rw [(hA _).1]
    change leviSandwich d r (a.1.val + b.1.val) =
      (A a).1.val + (A b).1.val
    rw [map_add, (hA a).1, (hA b).1]
  · apply Subtype.ext
    rw [(hA _).2]
    change leviSandwich d r
        (a.2.val + (radicalCorrection X Z hp a.1 b.1).val + b.2.val) =
      (A a).2.val + (radicalCorrection X Z hp (A a).1 (A b).1).val +
        (A b).2.val
    rw [map_add, map_add, (hA a).2, (hA b).2,
      levi_action_correction d r hr X Z hp A hA a b]

end BMSZ.Theory.LeviExtension
