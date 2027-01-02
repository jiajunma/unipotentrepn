import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Upper support gives its canonical three block readings. -/
theorem levi_support_decomposition (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (p : Matrix κ κ ℂ) (hp : leviSupport l p) : p = (leviBlock l 0 p) + ((leviBlock l 1 p) + (leviBlock l 2 p)) := by
  classical
  apply Matrix.ext
  intro i j
  by_cases hij : l i < l j
  · have hzero : p i j = 0 := hp i j hij
    have h0 : l i - l j ≠ 0 := by omega
    have h1 : l i - l j ≠ 1 := by omega
    have h2 : l i - l j ≠ 2 := by omega
    simp [leviBlock, Matrix.of_apply, Matrix.add_apply, hzero, h0, h1, h2]
  · obtain ⟨hli0, hli1⟩ := hl i
    obtain ⟨hlj0, hlj1⟩ := hl j
    have hdiff : l i - l j = 0 ∨ l i - l j = 1 ∨ l i - l j = 2 := by
      omega
    rcases hdiff with h | h | h
    · simp [leviBlock, Matrix.of_apply, Matrix.add_apply, h]
    · simp [leviBlock, Matrix.of_apply, Matrix.add_apply, h]
    · simp [leviBlock, Matrix.of_apply, Matrix.add_apply, h]

end BMSZ.Theory.LeviExtension
