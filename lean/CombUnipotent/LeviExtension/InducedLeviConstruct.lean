import CombUnipotent.LeviExtension.InducedLeviProduct
import CombUnipotent.LeviExtension.InducedLeviProductGrades
import CombUnipotent.LeviExtension.InducedImageMember
import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The chart product always gives a real upper isometry with the selected diagonal. -/
theorem levi_construct (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hc : C 1 = 1) (hs : s 1 = 1) (hC : ∀ a b, C (a * b) = C a * C b) (hS : ∀ a b, s (a * b) = s b * s a) (d : Matrix κ κ ℂ) (hd : leviDiagonal l C s d) (x u : Matrix κ κ ℂ) (hx : radicalSlice l 1 C s x) (hu : radicalSlice l 2 C s u) : leviParabolic l C s (d * radicalMatrix x u) ∧ leviBlock l 0 (d * radicalMatrix x u) = d := by
  have hy := radical_upper_of_coordinates l hl C s hc hs hC hS x u hx hu
  have hprod := levi_diagonal_product l C s hC hS d hd (radicalMatrix x u) hy
  have hgrades := levi_diagonal_product_grades l C s d hd (radicalMatrix x u) hy
  unfold leviParabolic
  tauto

end BMSZ.Theory.LeviExtension
