import CombUnipotent.Analytic.UnitExponentialComparison
import CombUnipotent.Analytic.ComparisonCenter
import CombUnipotent.Analytic.AdjointComparison
import CombUnipotent.Analytic.DifferentialComparison

/-! # Lie brackets and the differential of a unit automorphism -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem unit_hom_bracket {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S]
    [FiniteDimensional ℂ S] (φ : Rˣ →* Sˣ) (A : R →L[ℂ] S) (h : UnitDerivative φ A) (x y : R) :
    A ⁅x, y⁆ = ⁅A x, A y⁆ := by
  have hc : ExpCompatible (unitData R) (unitData S) φ A.toLinearMap := unit_hom_exp φ A h
  exact compatible_bracket (unitData R) (unitData S) φ A.toLinearMap hc x y

theorem unit_hom_adjoint {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S]
    [FiniteDimensional ℂ S] (φ : Rˣ →* Sˣ) (A : R →L[ℂ] S) (h : UnitDerivative φ A) (u : Rˣ) (x : R) :
    A (unitAdj R u x) = unitAdj S (φ u) (A x) := by
  have hc : ExpCompatible (unitData R) (unitData S) φ A.toLinearMap :=
    unit_hom_exp φ A h
  exact intertwines_adjoint (unitData R) (unitData S) φ A.toLinearMap hc u x

theorem unit_derivative_bijective {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] (σ : Rˣ ≃* Rˣ) (A : R →L[ℂ] R) (h : UnitDerivative σ.toMonoidHom A) :
    Function.Bijective A := by
  have hi : Function.Injective A :=
    unit_hom_injective_derivative σ.toMonoidHom A
      (unit_hom_exp σ.toMonoidHom A h) σ.injective
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hi⟩

end BMSZ.Counting.Analytic
