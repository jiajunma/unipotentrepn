import CombUnipotent.Orbit.Eigenflag.SignedSeries
import CombUnipotent.Orbit.Eigenflag.ScalarZero
import CombUnipotent.Orbit.Eigenflag.SeriesComplete
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # The kernel of the central coordinate restriction -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module MvPowerSeries
open scoped Pointwise

/-- A series vanishes on the central slice exactly when the scalar divides it. -/
theorem orbit_series_kernel {α : Type}
    (q : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries α ℂ)
    (g : MvPowerSeries α ℂ →ₐ[ℂ] MvPowerSeries (Option α) ℂ)
    (h : g.comp q = scalar_zero none) (hz : q (X none) = 0)
    (x : MvPowerSeries (Option α) ℂ) :
  q x = 0 ↔ X none ∣ x := by
  constructor
  · intro hx
    apply (scalar_zero_iff none x).mp
    rw [← h, AlgHom.comp_apply, hx, _root_.map_zero]
  · rintro ⟨y, rfl⟩
    rw [_root_.map_mul, hz, zero_mul]

end BMSZ.Orbit.Eigenflag
