import CombUnipotent.Analytic.UnitLieDerivative

/-! # Lie maps from complex differentials -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

/-- A complex differential at the identity gives a homomorphism of the commutator Lie algebras. -/
def unitLieMap {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S]
    [FiniteDimensional ℂ S] (φ : Rˣ →* Sˣ) (A : R →L[ℂ] S) (h : UnitDerivative φ A) :
    R →ₗ⁅ℂ⁆ S where
  toLinearMap := A.toLinearMap
  map_lie' := fun {x y} => unit_hom_bracket φ A h x y

/-- The derivative of a unit automorphism as an equivalence of Lie algebras. -/
def unitAutLie {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] (σ : Rˣ ≃* Rˣ) (A : R →L[ℂ] R)
    (h : UnitDerivative σ.toMonoidHom A) : R ≃ₗ⁅ℂ⁆ R :=
  LieEquiv.ofBijective (unitLieMap σ.toMonoidHom A h) (unit_derivative_bijective σ A h)

end BMSZ.Counting.Analytic
