import CombUnipotent.LeviExtension.LineEvaluation
import CombUnipotent.LeviExtension.AxisRetraction
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FinCases

/-! # The shifted chart on the localized line -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension.Columns Module MvPolynomial

/-- A zero localized row stays zero after multiplying by the row shift. -/
theorem fibre_component_chart (p : Plane) (a n : ℕ) (h : coeffMap (atFibre (component a n p)) = 0) :
  atFibre (Columns.t ^ a * component a n p) = 0 := by
  have h' : atFibre (component a n p) = 0 := by
    letI : origin.IsPrime := origin_prime
    apply IsLocalization.injective Scalars origin.primeCompl_le_nonZeroDivisors
    rw [map_zero]
    exact h
  rw [map_mul, h', mul_zero]

end BMSZ.Theory.LeviExtension.CompactLift
