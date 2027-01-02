import CombUnipotent.LeviExtension.InducedLeviReality
import CombUnipotent.LeviExtension.InducedLeviIso
import CombUnipotent.LeviExtension.InducedLeviBlock
import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The diagonal reading lands in the real Levi equations. -/
theorem levi_diagonal (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hgC : ∀ j x, radicalGrade l j x → radicalGrade l j (C x)) (hgs : ∀ j x, radicalGrade l j x → radicalGrade l j (s x)) (p : Matrix κ κ ℂ) (hp : leviParabolic l C s p) : leviDiagonal l C s (leviBlock l 0 p) := by
  exact ⟨levi_block_grade l 0 p, levi_diagonal_real l hl C hgC p hp.1 hp.2.1, levi_diagonal_isometry l hl s hgs p hp.1 hp.2.2⟩

end BMSZ.Theory.LeviExtension
