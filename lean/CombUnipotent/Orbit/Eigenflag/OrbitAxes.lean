import CombUnipotent.Orbit.Eigenflag.OrbitSeriesSection
import CombUnipotent.Orbit.Eigenflag.OrbitSeriesCoordinate
import CombUnipotent.Orbit.Eigenflag.OrbitSeriesComposite
import CombUnipotent.Orbit.Eigenflag.OrbitSeriesKernel
import CombUnipotent.Orbit.Eigenflag.SeriesScalarJacobson
import Mathlib.RingTheory.Localization.FractionRing

/-! # Central and punctured transverse restrictions of the positive coordinates -/

noncomputable section
namespace BMSZ.Orbit.Eigenflag
open MvPowerSeries

variable (α : Type) [Finite α]

/-- Restrict to the central orbit by setting the scalar equal to zero. -/
def orbit_restriction :
    MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries α ℂ :=
  centered_subst (fun i ↦ i.elim 0 X) (by rintro (_|i) <;> simp)

/-- Include series in the orbit variables into the full positive section. -/
def orbit_section : MvPowerSeries α ℂ →ₐ[ℂ] MvPowerSeries (Option α) ℂ :=
  centered_subst (fun i ↦ X (some i)) (fun _ ↦ constantCoeff_X _)

theorem orbit_restriction_split :
    (orbit_restriction α).comp (orbit_section α) = AlgHom.id ℂ _ ∧
    (orbit_section α).comp (orbit_restriction α) = scalar_zero none ∧
    (∀ x, orbit_restriction α x = 0 ↔ X none ∣ x) := by
  have hq (i : α) : orbit_restriction α (X (some i)) = X i :=
    centered_subst_X _ _
  have hz : orbit_restriction α (X none) = 0 := centered_subst_X _ _
  have hg (i : α) : orbit_section α (X i) = X (some i) := centered_subst_X _ _
  have h := orbit_series_composite _ _ hq hg hz orbit_series_coordinate
  exact ⟨orbit_series_section _ _ hq hg,h,orbit_series_kernel _ _ h hz⟩

/-- Set every orbit coordinate to zero and pass to the fraction field
of the one-variable power series ring. -/
def transverse_series : MvPowerSeries (Option α) ℂ →+*
    FractionRing (MvPowerSeries Unit ℂ) :=
  (algebraMap _ _).comp (centered_subst
    (fun i : Option α ↦ i.elim (X () : MvPowerSeries Unit ℂ) (fun _ ↦ 0))
    (by rintro (_|i) <;> simp)).toRingHom

theorem transverse_series_values :
    transverse_series α (X none) ≠ 0 ∧
    ∀ i : α, transverse_series α (X (some i)) = 0 := by
  constructor
  · simp only [transverse_series,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom,centered_subst_X,Option.elim_none]
    have : IsDomain (MvPowerSeries Unit ℂ) := NoZeroDivisors.to_isDomain _
    have hn : (X () : MvPowerSeries Unit ℂ) ≠ 0 := by
      intro h
      have hz := congrArg (coeff (Finsupp.single () 1)) h
      simp [coeff_X] at hz
    intro h
    apply hn
    apply IsFractionRing.injective (MvPowerSeries Unit ℂ) (FractionRing (MvPowerSeries Unit ℂ))
    rw [_root_.map_zero]
    exact h
  · intro i
    simp [transverse_series,centered_subst_X]

end BMSZ.Orbit.Eigenflag
