import CombUnipotent.Analytic.UnitExponentialComparison
import CombUnipotent.Analytic.ComparisonCenter
import CombUnipotent.Analytic.AdjointComparison
import CombUnipotent.Analytic.DifferentialComparison

/-! # Recognizing inner and algebraic maps on units -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem unit_hom_is_inner {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] (φ : Rˣ →* Rˣ) (A : R →L[ℂ] R) (h : UnitDerivative φ A) (u : Rˣ) :
    φ = (MulAut.conj u).toMonoidHom ↔ ∀ x : R, A x = unitAdj R u x := by
  refine (unit_hom_compare_derivatives φ A h ((MulAut.conj u).toMonoidHom)
    ((unitAdj R u).toContinuousLinearEquiv : R →L[ℂ] R) (unit_inner_derivative u)).trans ?_
  constructor
  · intro hA x
    simpa using congrArg (fun L : R →L[ℂ] R => L x) hA
  · intro hA
    apply ContinuousLinearMap.ext
    intro x
    simpa using hA x

theorem unit_hom_algebra_test {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S]
    [FiniteDimensional ℂ S] (φ : Rˣ →* Sˣ) (A : R →L[ℂ] S) (h : UnitDerivative φ A) (f : R →ₐ[ℂ] S) :
    φ = Units.map f.toMonoidHom ↔ ∀ x : R, A x = f x := by
  rw [unit_hom_compare_derivatives φ A h (Units.map f.toMonoidHom)
    f.toLinearMap.toContinuousLinearMap (unit_algebra_derivative f)]
  constructor
  · intro hAB x
    exact congrArg (fun g : R →L[ℂ] S => g x) hAB
  · intro hpoint
    apply ContinuousLinearMap.ext
    intro x
    exact hpoint x

end BMSZ.Counting.Analytic
