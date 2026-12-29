import CombUnipotent.Orbit.Eigenflag.Regular
import CombUnipotent.Orbit.Eigenflag.CompletedEquation

/-! # Regular maps give formal solutions of the full vanishing ideal -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open MvPolynomial

variable {σ τ : Type*} {E : Type*} [AddCommGroup E] [Module ℂ E]
  {e : E ≃ₗ[ℂ] (σ → ℂ)} {R A : Type*} [CommRing R] [Algebra ℂ R]
  [CommRing A] [Algebra ℂ A] {x : σ → R} {f g : E → ℂ} {b c : R}

variable {U : Type*} [AddCommGroup U] [Module ℂ U]
  {v : U ≃ₗ[ℂ] (τ → ℂ)} {F : E → U} {S : Set U}

/-- A formal variable tuple is local at zero. -/
theorem local_point.series (σ : Type*) :
    local_point (MvPowerSeries.X : σ → MvPowerSeries σ ℂ) := by
  intro q hq
  rw [MvPowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
  change MvPowerSeries.constantCoeff (expand_at_zero σ ℂ q) ≠ 0
  rw [expand_point]
  exact hq

theorem rational_value.constantCoeff {d : MvPowerSeries σ ℂ}
    (h : rational_value e MvPowerSeries.X f d) :
    MvPowerSeries.constantCoeff d = f 0 := by
  have hu := h.map (BMSZ.Orbit.Eigenflag.origin σ ℂ)
  have he : (fun i ↦ BMSZ.Orbit.Eigenflag.origin σ ℂ (MvPowerSeries.X i)) = (0 : σ → ℂ) :=
    funext MvPowerSeries.constantCoeff_X
  rw [he] at hu
  exact hu.origin

/-- A centered regular family landing in S on a neighborhood
gives a formal solution of the entire vanishing ideal of S. -/
theorem regular_expansion (h₀ : F 0 = 0)
    (hr : ∀ i, regular e (fun y ↦ v (F y) i))
    (hS : near_zero e (fun y ↦ F y ∈ S)) :
    ∃ z : τ → MvPowerSeries σ ℂ,
      (∀ i, rational_value e MvPowerSeries.X (fun y ↦ v (F y) i) (z i)) ∧
      (∀ i, MvPowerSeries.constantCoeff (z i) = 0) ∧
      ∀ p ∈ vanishing_set v S, aeval z p = 0 := by
  choose z hz using fun i ↦ (hr i).evaluate (local_point.series σ)
  refine ⟨z,hz,fun i ↦ ?_,fun p hp ↦ ?_⟩
  · rw [(hz i).constantCoeff,h₀,map_zero,Pi.zero_apply]
  · have hm := rational_value.substitute (F := fun y ↦ v (F y)) hz p
    exact hm.zero_on (local_point.series σ) (hS.mono (fun y hy ↦ hp _ hy))

end BMSZ.Orbit.Eigenflag
