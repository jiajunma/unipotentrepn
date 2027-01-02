import CombUnipotent.LeviExtension.InducedLeviRecover
import CombUnipotent.LeviExtension.InducedHomeSkew
import CombUnipotent.LeviExtension.InducedHomeGrades
import CombUnipotent.LeviExtension.InducedHomeModel
import CombUnipotent.LeviExtension.InducedLeviModel
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- The readings recover both matrix values on a factored element. -/
theorem levi_home_factor (l : κ → ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hs : s 1 = 1) (hS : ∀ a b, s (a * b) = s b * s a) (d : Matrix κ κ ℂ) (hd : leviDiagonal l C s d) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hX : ∀ x, x ∈ X ↔ radicalSlice l 1 C s x) (hZ : ∀ x, x ∈ Z ↔ radicalSlice l 2 C s x) (a : X × Z) : leviBlock l 1 (leviHalfSkew s (s (leviBlock l 0 (d * radicalChart X Z a)) * (d * radicalChart X Z a))) = a.1.val ∧ leviBlock l 2 (leviHalfSkew s (s (leviBlock l 0 (d * radicalChart X Z a)) * (d * radicalChart X Z a))) = a.2.val := by
  have hx := (hX a.1.val).mp a.1.property
  have hz := (hZ a.2.val).mp a.2.property
  have hfactor := (levi_read_factors l C s hs hS (d * radicalChart X Z a) d hd a.1.val a.2.val hx hz rfl).2
  rw [levi_home_skew, hfactor]
  exact levi_home_grades l a.1.val a.2.val hx.1 hz.1

end BMSZ.Theory.LeviExtension
