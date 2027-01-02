import CombUnipotent.LeviExtension.InducedAxisCancel
import CombUnipotent.LeviExtension.InducedLeviRight
import CombUnipotent.LeviExtension.InducedAxisModel
import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Set
open scoped Classical

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- Taking the adjoint twice recovers the diagonal. -/
theorem levi_action_adjoint_inverse (l : κ → ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hs : s 1 = 1) (hS : ∀ a b, s (a * b) = s b * s a) (d : Matrix κ κ ℂ) (hd : leviDiagonal l C s d) : s (s d) = d := by
  apply levi_action_cancel (s d) d hd.2.2
  have h := congrArg s (levi_diagonal_right l C s d hd)
  rw [hS, hs] at h
  exact h

end BMSZ.Theory.LeviExtension
