import CombUnipotent.LeviExtension.InducedAxisCancel
import CombUnipotent.LeviExtension.InducedLeviRight
import CombUnipotent.LeviExtension.InducedAxisModel
import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Set
open scoped Classical

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- The inverse is real. -/
theorem levi_action_real_inverse (l : κ → ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hc : C 1 = 1) (hC : ∀ a b, C (a * b) = C a * C b) (d : Matrix κ κ ℂ) (hd : leviDiagonal l C s d) : C (s d) = s d := by
  refine levi_action_cancel d (s d) (levi_diagonal_right l C s d hd) (C (s d)) ?_
  have h := congrArg C hd.2.2
  rw [hC, hd.2.1, hc] at h
  exact h

end BMSZ.Theory.LeviExtension
