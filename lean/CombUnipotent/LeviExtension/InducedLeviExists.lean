import CombUnipotent.LeviExtension.InducedLeviUnit
import CombUnipotent.LeviExtension.InducedImageRecover
import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Each real upper isometry factors through a real diagonal and two real skew slices. -/
theorem levi_exists_factorization (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hc : C 1 = 1) (hs : s 1 = 1) (hgC : ∀ j x, radicalGrade l j x → radicalGrade l j (C x)) (hgs : ∀ j x, radicalGrade l j x → radicalGrade l j (s x)) (hC : ∀ a b, C (a * b) = C a * C b) (hS : ∀ a b, s (a * b) = s b * s a) (p : Matrix κ κ ℂ) (hp : leviParabolic l C s p) : ∃ d x u, leviDiagonal l C s d ∧ radicalSlice l 1 C s x ∧ radicalSlice l 2 C s u ∧ p = d * radicalMatrix x u := by
  have hd : leviDiagonal l C s (leviBlock l 0 p) := by
    solve_by_elim (maxDepth := 20) [levi_diagonal]
  have hy := levi_unit_factor l hl C s hgC hgs hC hS p hp
  obtain ⟨x, u, hx, hu, he⟩ :=
    radical_upper_coordinates l hl C s hc hs hgC hgs hC hS _ hy
  refine ⟨leviBlock l 0 p, x, u, hd, hx, hu, ?_⟩
  rw [← he]
  first
  | solve_by_elim (maxDepth := 20) [levi_diagonal_return]
  | (symm; solve_by_elim (maxDepth := 20) [levi_diagonal_return])
  | exact?
  | (symm; exact?)

end BMSZ.Theory.LeviExtension
