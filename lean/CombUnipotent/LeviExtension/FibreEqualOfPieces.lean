import CombUnipotent.LeviExtension.LineEvaluation
import CombUnipotent.LeviExtension.AxisRetraction
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FinCases

/-! # Detection by homogeneous projections -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension.Columns Module MvPolynomial

/-- Finite reconstruction of each difference gives equality from all degrees. -/
theorem fibre_equal_of_pieces {Y : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y] [IsScalarTower ℂ Plane Y]
    (F : ℕ → End ℂ Y) (hs : ∀ y, ∃ n, ∑ i ∈ Finset.range n, F i y = y)
    {x y : Y} (h : ∀ i, F i x = F i y) :
  x = y := by
  apply sub_eq_zero.mp
  obtain ⟨n, hn⟩ := hs (x - y)
  rw [← hn]
  apply Finset.sum_eq_zero
  intro i hi
  rw [map_sub, h i, sub_self]

end BMSZ.Theory.LeviExtension.CompactLift
