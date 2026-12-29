import CombUnipotent.Analytic.ExpLines
import CombUnipotent.Analytic.LieImages
import CombUnipotent.Analytic.Ratios
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Tests for transporting integral and even elements -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem period_pullback {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) (p x : L) :
    AnalyticallyIntegral E (A p) (A x) ↔ SemisimpleElement (A x) ∧ periodDefect D p x ∈ φ.ker := by
  rw [period_trivial_iff E (A p) (A x), MonoidHom.mem_ker, ← period_image D E φ A hc p x]

theorem even_pullback {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) (p h : L) :
    AnalyticallyEven E (A p) (A h) ↔ SemisimpleElement ((2 : ℂ)⁻¹ • A h) ∧ neutralDefect D p h ∈ φ.ker := by
  unfold AnalyticallyEven
  rw [period_trivial_iff E, MonoidHom.mem_ker, ← neutral_of_period D p h,
    period_image D E φ A hc, map_smul]

theorem defect_lift_uniqueness {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] [PreconnectedSpace G]
    {h e f h' e' f' : L} [T2Space G] (t : Triple h e f) (u : Triple h' e' f')
    (he : e' ∈ adjointOrbit D e) (hh : EvenWeights h) (p : L) :
    neutralDefect D p h' = neutralDefect D p h := by
  have hz : neutralExp D h ∈ Subgroup.center G :=
    (central_iff_even D (neutral_span t)).mpr hh
  unfold neutralDefect
  rw [(central_value_iff D t u he hz).mp rfl]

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

theorem defect_transfer_composite {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H]
    [TopologicalSpace H] {M : Type*} [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M)
    (φ : G →* H) (A : L →ₗ[ℂ] M) (hc : ExpCompatible D E φ A) {K : Type*} [Group K] (ψ : H →* K)
    (p h : L) :
    neutralDefect D p h ∈ (ψ.comp φ).ker ↔ neutralDefect E (A p) (A h) ∈ ψ.ker := by
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply]
  rw [← neutral_of_period D p h, period_image D E φ A hc, map_smul,
    neutral_of_period E (A p) (A h)]

end BMSZ.Counting.Analytic
