import CombUnipotent.LeviExtension.InducedAxisReal
import CombUnipotent.LeviExtension.InducedAxisAdjoint
import CombUnipotent.LeviExtension.InducedLeviRight
import CombUnipotent.LeviExtension.InducedAxisModel
import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Set
open scoped Classical

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- The adjoint diagonal satisfies the full diagonal equations. -/
theorem levi_action_inverse (l : κ → ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hc : C 1 = 1) (hs : s 1 = 1) (hgs : ∀ j x, radicalGrade l j x → radicalGrade l j (s x)) (hC : ∀ a b, C (a * b) = C a * C b) (hS : ∀ a b, s (a * b) = s b * s a) (d : Matrix κ κ ℂ) (hd : leviDiagonal l C s d) : leviDiagonal l C s (s d) := by
  refine ⟨hgs 0 d hd.1, levi_action_real_inverse l C s hc hC d hd, ?_⟩
  rw [levi_action_adjoint_inverse l C s hs hS d hd]
  exact levi_diagonal_right l C s d hd

end BMSZ.Theory.LeviExtension
