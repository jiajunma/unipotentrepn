import CombUnipotent.Orbit.Eigenflag.SeriesPoint
import CombUnipotent.Orbit.Eigenflag.SeriesComplete
import CombUnipotent.Orbit.Eigenflag.QuotientComplete
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-! # The complete ring of a system of equations -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {f : A →ₐ[K] B} {p : B →ₐ[K] K}

open MvPowerSeries

variable {σ : Type*}

variable {τ : Type*}

variable {E : Set (MvPowerSeries σ K)}
  {w : τ → MvPowerSeries σ K} {z : σ → MvPowerSeries τ K}

/-- Test the original equations on a dual-number point at
the origin. The equation set is arbitrary. -/
def solves_dual (E : Set (MvPowerSeries σ K))
    (u : MvPowerSeries σ K →ₐ[K] TrivSqZeroExt K K) : Prop :=
  (∀ a, (u a).fst = origin σ K a) ∧ ∀ a ∈ E, u a = 0

/-- A formal solution factors through the equation ideal itself. -/
def through_equations (g : MvPowerSeries σ K →ₐ[K] B)
    (he : ∀ a ∈ E, g a = 0) : MvPowerSeries σ K ⧸ Ideal.span E →ₐ[K] B :=
  Ideal.Quotient.liftₐ _ g (show Ideal.span E ≤ RingHom.ker g.toRingHom
    from Ideal.span_le.mpr he)

theorem through_equations_comp {g : MvPowerSeries σ K →ₐ[K] B}
    (he : ∀ a ∈ E, g a = 0) :
    (through_equations g he).comp (Ideal.Quotient.mkₐ K (Ideal.span E)) = g :=
  Ideal.Quotient.liftₐ_comp _ _ _

/-- On the quotient, every rational point has the correct adic
completeness, for the image of the original point ideal. -/
theorem equations_complete [Finite σ]
    (q : MvPowerSeries σ K ⧸ Ideal.span E →ₐ[K] K) :
    IsAdicComplete (RingHom.ker q.toRingHom) (MvPowerSeries σ K ⧸ Ideal.span E) := by
  have : IsAdicComplete (RingHom.ker
      (q.comp (Ideal.Quotient.mkₐ K (Ideal.span E))).toRingHom) (MvPowerSeries σ K) := by
    rw [series_point (q.comp (Ideal.Quotient.mkₐ K (Ideal.span E)))]
    exact origin_complete
  exact quotient_point_complete _ q

end BMSZ.Orbit.Eigenflag
