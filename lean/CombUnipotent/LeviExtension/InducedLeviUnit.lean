import CombUnipotent.LeviExtension.InducedLeviStrip
import CombUnipotent.LeviExtension.InducedLeviReal
import CombUnipotent.LeviExtension.InducedLeviIsometric
import CombUnipotent.LeviExtension.InducedLeviReturn
import CombUnipotent.LeviExtension.InducedLeviModel
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Removing the diagonal gives an actual upper isometry with identity diagonal. -/
theorem levi_unit_factor (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hgC : ∀ j x, radicalGrade l j x → radicalGrade l j (C x)) (hgs : ∀ j x, radicalGrade l j x → radicalGrade l j (s x)) (hC : ∀ a b, C (a * b) = C a * C b) (hS : ∀ a b, s (a * b) = s b * s a) (p : Matrix κ κ ℂ) (hp : leviParabolic l C s p) : radicalUpper l C s (s (leviBlock l 0 p) * p) := by
  obtain ⟨x, h, hx, hh, hy⟩ :=
    levi_strip_diagonal l hl C s hgC hgs p hp
  have hd : leviDiagonal l C s (leviBlock l 0 p) := by
    apply levi_diagonal <;> assumption
  refine ⟨⟨x, h, hx, hh, hy⟩, ?_, ?_⟩
  · apply levi_factor_real l C s hC (leviBlock l 0 p) hd
    rw [levi_diagonal_return l C s (leviBlock l 0 p) hd p]
    exact hp.2.1
  · apply levi_factor_isometry l C s hS (leviBlock l 0 p) hd
    rw [levi_diagonal_return l C s (leviBlock l 0 p) hd p]
    exact hp.2.2

end BMSZ.Theory.LeviExtension
