import CombUnipotent.Orbit.Eigenflag.SignedSeries
import CombUnipotent.Orbit.Eigenflag.ScalarZero
import CombUnipotent.Orbit.Eigenflag.SeriesComplete
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # A section for the central specialization -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module MvPowerSeries
open scoped Pointwise

/-- The orbit variables survive the two substitutions unchanged. -/
theorem orbit_series_section {α : Type} [Finite α]
    (q : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries α ℂ)
    (g : MvPowerSeries α ℂ →ₐ[ℂ] MvPowerSeries (Option α) ℂ)
    (hq : ∀ i, q (X (some i)) = X i) (hg : ∀ i, g (X i) = X (some i)) :
  q.comp g = AlgHom.id ℂ (MvPowerSeries α ℂ) := by
  have : IsAdicComplete (RingHom.ker (origin α ℂ).toRingHom) (MvPowerSeries α ℂ) :=
    origin_complete
  apply series_agreement (origin α ℂ)
  intro i
  rw [AlgHom.comp_apply, hg, hq, AlgHom.id_apply]

end BMSZ.Orbit.Eigenflag
