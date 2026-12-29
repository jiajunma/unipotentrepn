import CombUnipotent.Orbit.Eigenflag.SeriesOrigin
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-! # Pointed substitutions into the parameter ring -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {f : A →ₐ[K] B} {p : B →ₐ[K] K}

open MvPowerSeries

variable {σ : Type*}

variable {τ : Type*}

/-- The only rational point of the power series ring is the
origin. This does not require continuity or finitely many variables. -/
theorem series_point (p : MvPowerSeries σ K →ₐ[K] K) : p = origin σ K := by
  apply AlgHom.ext
  intro a
  by_contra hn
  have hu : IsUnit (a - algebraMap K _ (p a)) := by
    rw [isUnit_iff_constantCoeff,map_sub,MvPowerSeries.algebraMap_apply,constantCoeff_C]
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hn))
  exact (hu.map p).ne_zero (by simp)

/-- Substitution into variables by series vanishing at the origin. -/
def centered_subst [Finite σ] (z : σ → MvPowerSeries τ K)
    (hz : ∀ i, constantCoeff (z i) = 0) :
    MvPowerSeries σ K →ₐ[K] MvPowerSeries τ K :=
  substAlgHom (hasSubst_of_constantCoeff_zero hz)

theorem centered_subst_X [Finite σ] {z : σ → MvPowerSeries τ K}
    (hz : ∀ i, constantCoeff (z i) = 0) (i : σ) :
    centered_subst z hz (X i) = z i :=
  substAlgHom_X _ _

end BMSZ.Orbit.Eigenflag
