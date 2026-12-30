import CombUnipotent.Orbit.Eigenflag.SignedSeries
import CombUnipotent.Orbit.Eigenflag.ScalarZero
import CombUnipotent.Orbit.Eigenflag.SeriesComplete
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # The endomorphism setting the parameter to zero -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module MvPowerSeries
open scoped Pointwise

/-- Recovery from the central slice keeps exactly the terms of scalar degree zero. -/
theorem orbit_series_composite {α : Type} [Finite α]
    (q : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries α ℂ)
    (g : MvPowerSeries α ℂ →ₐ[ℂ] MvPowerSeries (Option α) ℂ)
    (hq : ∀ i, q (X (some i)) = X i) (hg : ∀ i, g (X i) = X (some i))
    (hz : q (X none) = 0)
    (hs : ∀ i : α, scalar_zero (none : Option α)
      (X (some i) : MvPowerSeries (Option α) ℂ) = X (some i)) :
  g.comp q = scalar_zero none := by
  have : IsAdicComplete (RingHom.ker (origin (Option α) ℂ).toRingHom) (MvPowerSeries (Option α) ℂ) := origin_complete
  apply series_agreement (origin (Option α) ℂ)
  intro j
  cases j with
  | none =>
      rw [AlgHom.comp_apply, hz, _root_.map_zero]
      exact ((scalar_zero_iff _ _).mpr (dvd_refl _)).symm
  | some i =>
      rw [AlgHom.comp_apply, hq, hg, hs]

end BMSZ.Orbit.Eigenflag
