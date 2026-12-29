import CombUnipotent.Analytic.UnitLogarithmicCoordinates
import CombUnipotent.Analytic.ExponentialLogarithm
import CombUnipotent.Analytic.UnitExponentialComparison

/-! # Exponential germs and the derivative of the inverse -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem unit_derivative_iff_exp {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (φ : Rˣ →* Sˣ) (A : R →L[ℂ] S) :
    UnitDerivative φ A ↔ ∀ x : R, φ (unitExp x) = unitExp (A x) := by
  constructor
  · exact fun h x => unit_hom_exp φ A h x
  · intro ha
    obtain ⟨l, hl, hd, hi, hi0⟩ := unit_log_at_one (R := R)
    unfold UnitDerivative
    first
    | exact (unit_exp_coordinate_derivative A l hl hd).congr_of_eventuallyEq
        (unit_extension_exp_germ φ A ha l hi)
    | exact (unit_exp_coordinate_derivative A l hl hd).congr_of_eventuallyEq
        (unit_extension_exp_germ φ A ha l hi).symm

theorem unit_derivative_iff_local_exp {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (φ : Rˣ →* Sˣ)
    (A : R →L[ℂ] S) :
    UnitDerivative φ A ↔ ∀ᶠ x in 𝓝 (0 : R), φ (unitExp x) = unitExp (A x) := by
  constructor
  · intro h
    exact Filter.Eventually.of_forall (unit_hom_exp φ A h)
  · intro he
    have ha := unit_germ_forces_lines φ A he
    obtain ⟨l, hl, hd, hi, _⟩ := unit_log_at_one (R := R)
    unfold UnitDerivative
    exact (unit_exp_coordinate_derivative A l hl hd).congr_of_eventuallyEq
      (unit_extension_exp_germ φ A ha l hi)

theorem unit_derivative_inverse {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (σ : Rˣ ≃* Sˣ) (A : R ≃L[ℂ] S)
    (h : UnitDerivative σ.toMonoidHom (A : R →L[ℂ] S)) :
    UnitDerivative σ.symm.toMonoidHom (A.symm : S →L[ℂ] R) := by
  have ha : ∀ y : S, σ.symm.toMonoidHom (unitExp y) = unitExp ((A.symm : S →L[ℂ] R) y) :=
    unit_inverse_exp σ A (unit_hom_exp σ.toMonoidHom (A : R →L[ℂ] S) h)
  obtain ⟨l, hl, hd, hi, _⟩ := unit_log_at_one (R := S)
  unfold UnitDerivative
  apply (unit_exp_coordinate_derivative (A.symm : S →L[ℂ] R) l hl hd).congr_of_eventuallyEq
  exact unit_extension_exp_germ σ.symm.toMonoidHom (A.symm : S →L[ℂ] R) ha l hi

end BMSZ.Counting.Analytic
