import CombUnipotent.Orbit.Eigenflag.SignedSeries
import CombUnipotent.Orbit.Eigenflag.ScalarZero
import CombUnipotent.Orbit.Eigenflag.SeriesComplete
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # A parameter in the Jacobson radical -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module MvPowerSeries
open scoped Pointwise

/-- Each variable of a complex power series ring belongs to its Jacobson radical. -/
theorem series_scalar_jacobson {α : Type} (i : α) :
  (X i : MvPowerSeries α ℂ) ∈ Ideal.jacobson ⊥ := by
  apply IsLocalRing.maximalIdeal_le_jacobson
  change ¬ IsUnit (X i : MvPowerSeries α ℂ)
  rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_X]
  exact not_isUnit_zero

end BMSZ.Orbit.Eigenflag
