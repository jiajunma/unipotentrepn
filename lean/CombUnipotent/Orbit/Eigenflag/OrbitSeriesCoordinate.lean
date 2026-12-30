import CombUnipotent.Orbit.Eigenflag.SignedSeries
import CombUnipotent.Orbit.Eigenflag.ScalarZero
import CombUnipotent.Orbit.Eigenflag.SeriesComplete
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # An orbit coordinate away from the parameter -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module MvPowerSeries
open scoped Pointwise

/-- Removing every positive scalar degree fixes each of the other variables. -/
theorem orbit_series_coordinate {α : Type} (i : α) :
  scalar_zero (none : Option α) (X (some i) : MvPowerSeries (Option α) ℂ) = X (some i) := by
  classical
  apply MvPowerSeries.ext
  intro m
  by_cases h : m = Finsupp.single (some i) 1
  · subst m
    simp [coeff_scalar_zero, coeff_X, Finsupp.single_eq_of_ne]
  · simp [coeff_scalar_zero, coeff_X, h]

end BMSZ.Orbit.Eigenflag
