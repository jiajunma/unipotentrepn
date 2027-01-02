import CombUnipotent.LeviExtension.InducedLeviConstruct
import CombUnipotent.LeviExtension.InducedLeviExists
import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The real upper equations are equivalent to the diagonal and skew factorization. -/
theorem levi_factorization (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hc : C 1 = 1) (hs : s 1 = 1) (hgC : ∀ j x, radicalGrade l j x → radicalGrade l j (C x)) (hgs : ∀ j x, radicalGrade l j x → radicalGrade l j (s x)) (hC : ∀ a b, C (a * b) = C a * C b) (hS : ∀ a b, s (a * b) = s b * s a) (p : Matrix κ κ ℂ) : leviParabolic l C s p ↔ ∃ d x u, leviDiagonal l C s d ∧ radicalSlice l 1 C s x ∧ radicalSlice l 2 C s u ∧ p = d * radicalMatrix x u := by
  constructor
  · intro hp
    exact levi_exists_factorization l hl C s hc hs hgC hgs hC hS p hp
  · rintro ⟨d, x, u, hd, hx, hu, rfl⟩
    exact (levi_construct l hl C s hc hs hC hS d hd x u hx hu).1

end BMSZ.Theory.LeviExtension
