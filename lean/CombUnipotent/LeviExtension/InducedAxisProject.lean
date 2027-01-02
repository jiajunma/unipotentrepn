import CombUnipotent.LeviExtension.InducedAxisCancel
import CombUnipotent.LeviExtension.InducedLeviRight
import CombUnipotent.LeviExtension.InducedAxisModel
import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Set
open scoped Classical

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- The inverse projects to the adjoint diagonal. -/
theorem levi_action_project (l : κ → ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (d : Matrix κ κ ℂ) (hd : leviDiagonal l C s d) (ρ : H →* (Matrix κ κ ℂ)) (g : H) (hg : ρ g = d) : ρ g⁻¹ = s d := by
  apply levi_action_cancel d (s d) (levi_diagonal_right l C s d hd)
  rw [← hg, ← map_mul, inv_mul_cancel, map_one]

end BMSZ.Theory.LeviExtension
