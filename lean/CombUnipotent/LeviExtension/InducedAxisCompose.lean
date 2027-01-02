import CombUnipotent.LeviExtension.InducedAxisReverse
import CombUnipotent.LeviExtension.InducedAxisModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Set
open scoped Classical

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- The coordinate map from the inverse diagonal undoes the first. -/
theorem levi_action_compose (d r : Matrix κ κ ℂ) (hr : r * d = 1) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (A : (X × Z) →ₗ[ℝ] (X × Z)) (hA : (∀ a : X × Z, (A a).1.val = leviSandwich d r a.1.val ∧ (A a).2.val = leviSandwich d r a.2.val)) (B : (X × Z) →ₗ[ℝ] (X × Z)) (hB : (∀ a : X × Z, (B a).1.val = leviSandwich r d a.1.val ∧ (B a).2.val = leviSandwich r d a.2.val)) (a : X × Z) : B (A a) = a := by
  apply Prod.ext
  · apply Subtype.ext
    rw [(hB (A a)).1, (hA a).1, levi_action_reverse d r hr]
  · apply Subtype.ext
    rw [(hB (A a)).2, (hA a).2, levi_action_reverse d r hr]

end BMSZ.Theory.LeviExtension
