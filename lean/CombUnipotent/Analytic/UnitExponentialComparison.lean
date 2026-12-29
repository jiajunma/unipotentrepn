import CombUnipotent.Analytic.UnitDifferential
import CombUnipotent.Analytic.UnitGeneration
import CombUnipotent.Analytic.UnitHomGerms

/-! # Recovering homomorphisms from their complex derivative -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem unit_hom_exp {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] {S : Type*}
    [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (φ : Rˣ →* Sˣ) (A : R →L[ℂ] S)
    (h : UnitDerivative φ A) (x : R) :
    φ (unitExp x) = unitExp (A x) := by
  simpa only [one_smul] using
    unit_hom_line_of_deriv φ x (A x) (unit_curve_deriv_zero φ A h x) (1 : ℂ)

theorem unit_derivative_germ_test {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (φ : Rˣ →* Sˣ) (A : R →L[ℂ] S)
    (h : UnitDerivative φ A) (x : R) (v : S) :
    (∀ᶠ t : ℂ in 𝓝 0, φ (unitExp (t • x)) = unitExp (t • v)) ↔ A x = v := by
  constructor
  · intro he
    exact (unit_curve_deriv_zero φ A h x).unique (unit_hom_curve_unique φ x he)
  · intro hv
    subst v
    exact Filter.Eventually.of_forall fun t =>
      unit_hom_line_of_deriv φ x (A x) (unit_curve_deriv_zero φ A h x) t

theorem unit_hom_compare_derivatives {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S]
    (φ : Rˣ →* Sˣ) (A : R →L[ℂ] S) (h : UnitDerivative φ A) (ψ : Rˣ →* Sˣ) (B : R →L[ℂ] S)
    (k : UnitDerivative ψ B) :
    φ = ψ ↔ A = B := by
  constructor
  · intro hφ
    subst ψ
    exact unit_derivative_unique φ A h k
  · intro hAB
    subst B
    apply unit_hom_generated_ext
    intro x
    have hφ := unit_hom_line_of_deriv φ x (A x) (unit_curve_deriv_zero φ A h x) 1
    have hψ := unit_hom_line_of_deriv ψ x (A x) (unit_curve_deriv_zero ψ A k x) 1
    simpa using hφ.trans hψ.symm

theorem unit_algebra_derivative {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S]
    (f : R →ₐ[ℂ] S) :
    UnitDerivative (Units.map f.toMonoidHom) f.toLinearMap.toContinuousLinearMap := by
  exact extension_algebra_derivative f f.toLinearMap.toContinuousLinearMap (fun x => rfl)

theorem unit_curve_derivative_all {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (φ : Rˣ →* Sˣ) (A : R →L[ℂ] S)
    (h : UnitDerivative φ A) (x : R) (t : ℂ) :
    HasDerivAt (unitCurve φ x) (A x * unitCurve φ x t) t := by
  have h0 : HasDerivAt (unitCurve φ x) (A x) 0 :=
    unit_curve_deriv_zero φ A h x
  have hfun :
      (fun z : ℂ => unitCurve φ x z * unitCurve φ x t) =
        (fun z : ℂ => unitCurve φ x t * unitCurve φ x z) := by
    funext z
    rw [← unit_curve_add φ x z t, ← unit_curve_add φ x t z, add_comm z t]
  have hleft :
      HasDerivAt (fun z : ℂ => unitCurve φ x z * unitCurve φ x t)
        (A x * unitCurve φ x t) 0 :=
    h0.mul_const (unitCurve φ x t)
  have hright :
      HasDerivAt (fun z : ℂ => unitCurve φ x t * unitCurve φ x z)
        (unitCurve φ x t * A x) 0 :=
    h0.const_mul (unitCurve φ x t)
  have heq : A x * unitCurve φ x t = unitCurve φ x t * A x := by
    rw [hfun] at hleft
    exact hleft.unique hright
  rw [heq]
  exact curve_derivative_shift φ x (A x) h0 t

end BMSZ.Counting.Analytic
