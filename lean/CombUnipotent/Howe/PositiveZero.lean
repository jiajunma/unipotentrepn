import CombUnipotent.Howe.PositiveSlice

noncomputable section
namespace BMSZ.AC.PositiveQuotient

open Module
open scoped ComplexConjugate
variable {X : Type} [AddCommGroup X] [Module ℂ X]
  {B : Analysis.Positive.Form X} {U S R : Submodule ℂ X}

/-- Strict positivity detects zero vectors. -/
theorem zero_of_diagonal (hB : ∀ x, x ≠ 0 → 0 < (B x x).re) {x : X} (hx : B x x = 0) : x = 0 := by
  by_contra h
  have hpos := hB x h
  rw [hx] at hpos
  simp at hpos

end BMSZ.AC.PositiveQuotient
