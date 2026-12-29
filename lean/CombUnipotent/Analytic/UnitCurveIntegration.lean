import CombUnipotent.Analytic.UnitCurveReduction
import CombUnipotent.Analytic.UnitRightSpectrum
import CombUnipotent.Analytic.UnitCurveCalculus
import CombUnipotent.Analytic.UnitParameterSpace
import CombUnipotent.Analytic.DerivativeMaps
import CombUnipotent.Analytic.AlgebraPeriods
import CombUnipotent.Analytic.AlgebraTransport
import CombUnipotent.Analytic.UnitRegularLines

/-! # Integration of a derivative on one-parameter subgroups -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem unit_hom_line_of_deriv {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (φ : Rˣ →* Sˣ) (x : R) (v : S)
    (hd : HasDerivAt (unitCurve φ x) v 0) (t : ℂ) :
    φ (unitExp (t • x)) = unitExp (t • v) := by
  have h := curve_ode_identity φ x v
    (fun z => curve_ode_cancel φ x v z (curve_derivative_shift φ x v hd z)) t
  rw [smul_neg] at h
  apply mul_inv_eq_one.mp
  apply Units.ext
  exact h

theorem unit_hom_exp_ext {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] {S : Type*}
    [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (φ : Rˣ →* Sˣ) (ψ : Rˣ →* Sˣ)
    (h : ∀ x : R, φ (unitExp x) = ψ (unitExp x)) :
    ∀ᶠ u in 𝓝 (1 : Rˣ), φ u = ψ u := by
  filter_upwards [unit_exp_full (R := R)] with u hu
  rcases hu with ⟨x, rfl⟩
  exact h x

theorem unit_germ_inverse {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (φ : Rˣ →* Sˣ) (u : Rˣ) :
    unitExtension φ (↑u : R) * unitExtension φ (↑u⁻¹ : R) = 1 := by
  rw [extension_on_unit, extension_on_unit, map_inv, ← Units.val_mul]
  simp

theorem unit_derivative_iso_cancel {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (φ : Rˣ →* Sˣ) (A : R →L[ℂ] S)
    (h : UnitDerivative φ A) (ψ : Sˣ →* Rˣ) (B : S →L[ℂ] R) (k : UnitDerivative ψ B)
    (hi : ψ.comp φ = MonoidHom.id Rˣ) :
    Function.LeftInverse B A := by
  have hcomp : UnitDerivative (ψ.comp φ) (B.comp A) :=
    unit_derivative_comp φ A h ψ B k
  rw [hi] at hcomp
  have h_id : UnitDerivative (MonoidHom.id Rˣ) (ContinuousLinearMap.id ℂ R) := by
    apply (ContinuousLinearMap.id ℂ R).hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [Units.isOpen.mem_nhds (isUnit_one : IsUnit (1 : R))] with x hx
    obtain ⟨v, rfl⟩ := hx
    simpa using extension_on_unit (MonoidHom.id Rˣ) v
  have heq : B.comp A = ContinuousLinearMap.id ℂ R :=
    unit_derivative_unique (MonoidHom.id Rˣ) (B.comp A) hcomp h_id
  intro x
  have hx := congrArg (fun f : R →L[ℂ] R => f x) heq
  simpa using hx

end BMSZ.Counting.Analytic
