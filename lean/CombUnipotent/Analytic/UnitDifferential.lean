import CombUnipotent.Analytic.UnitGeometry
import CombUnipotent.Analytic.RegularActions
import CombUnipotent.Analytic.UnitConjugation
import CombUnipotent.Analytic.UnitLines
import CombUnipotent.Analytic.UnitLocal

/-! # Regular eigenvectors and differentiation in exponential coordinates -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem regular_eigen_exp {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] {x v : R}
    {a : ℂ} (h : x * v = a • v) :
    NormedSpace.exp x * v = Complex.exp a • v := by
  have hp : ∀ n : ℕ, x ^ n * v = a ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, ih, mul_smul_comm, h, smul_smul, pow_succ]
  rw [Complex.exp_eq_exp_ℂ]
  exact ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x).mul_right v).unique
    (by
      simpa only [smul_mul_assoc, hp, smul_smul, smul_eq_mul] using
        (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a).smul_const v)

theorem extension_algebra_derivative {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (φ : R →ₐ[ℂ] S) (A : R →L[ℂ] S)
    (he : ∀ x, A x = φ x) :
    UnitDerivative (Units.map φ.toMonoidHom) A := by
  classical
  unfold UnitDerivative
  have h_nhds : {x : R | IsUnit x} ∈ 𝓝 (1 : R) :=
    Units.isOpen.mem_nhds (by simp)
  apply A.hasFDerivAt.congr_of_eventuallyEq
  filter_upwards [h_nhds] with x hx
  have hx' : IsUnit x := hx
  simp only [unitExtension, dif_pos hx']
  rw [he x]
  first
  | exact congrArg (fun y : R => φ y) hx'.unit_spec
  | exact (congrArg (fun y : R => φ y) hx'.unit_spec).symm

theorem unit_curve_deriv_zero {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (φ : Rˣ →* Sˣ) (A : R →L[ℂ] S)
    (h : UnitDerivative φ A) (x : R) :
    HasDerivAt (unitCurve φ x) (A x) 0 := by
  classical
  have hg : HasDerivAt (fun t : ℂ => (↑(unitExp (t • x)) : R)) x 0 := unit_exp_deriv_line x
  have hg0 : (fun t : ℂ => (↑(unitExp (t • x)) : R)) 0 = 1 := by
    simp only [zero_smul, unit_exp_zero, Units.val_one]
  have ho : HasFDerivAt (unitExtension φ) A ((fun t : ℂ => (↑(unitExp (t • x)) : R)) 0) := by
    rw [hg0]
    exact h
  have hcomp : (unitExtension φ ∘ fun t : ℂ => (↑(unitExp (t • x)) : R)) = unitCurve φ x := by
    funext t
    change unitExtension φ (↑(unitExp (t • x)) : R) = unitCurve φ x t
    unfold unitExtension unitCurve
    rw [dif_pos (unitExp (t • x)).isUnit]
    have hu : ((unitExp (t • x)).isUnit).unit = unitExp (t • x) := by
      apply Units.ext
      exact IsUnit.unit_spec _
    rw [hu]
  have hc := ho.comp_hasDerivAt (0 : ℂ) hg
  rw [hcomp] at hc
  exact hc

end BMSZ.Counting.Analytic
