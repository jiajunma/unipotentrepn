import CombUnipotent.Analytic.ExpLines
import CombUnipotent.Analytic.LieImages
import CombUnipotent.Analytic.Ratios
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Tests for transporting integral and even elements -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem even_pullback {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) (p h : L) :
    AnalyticallyEven E (A p) (A h) ↔ SemisimpleElement ((2 : ℂ)⁻¹ • A h) ∧ neutralDefect D p h ∈ φ.ker := by
  unfold AnalyticallyEven
  rw [period_trivial_iff E, MonoidHom.mem_ker, ← neutral_of_period D p h,
    period_image D E φ A hc, map_smul]

theorem defect_adjoint_mask {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {p : L} (hp : PrincipalGenerators p) (h v : L) (a : ℂ)
    (hw : ⁅h, v⁆ = a • v) :
    D.adj (neutralDefect D p h) v = Complex.exp (π * Complex.I * a) • v := by
  rw [neutralDefect, map_mul, map_inv, principal_fixed D hp, inv_one, mul_one]
  simpa only [neutralExp] using adjoint_weight D h v a (π * Complex.I) hw

theorem period_adjoint_weight {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {p : L} (hp : PrincipalGenerators p) (x v : L) (a : ℂ)
    (hw : ⁅x, v⁆ = a • v) :
    D.adj (periodDefect D p x) v = Complex.exp (2 * π * Complex.I * a) • v := by
  rw [periodDefect, map_mul, map_inv, principal_fixed D hp, inv_one, mul_one]
  exact adjoint_weight D x v a (2 * π * Complex.I) hw

theorem exp_reflect_one {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) (hi : Function.Injective φ) (x : L) :
    E.exp (A x) = 1 ↔ D.exp x = 1 := by
  rw [← hc x]
  constructor
  · intro h
    exact hi (h.trans (map_one φ).symm)
  · intro h
    rw [h, map_one]

end BMSZ.Counting.Analytic
