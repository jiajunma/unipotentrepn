import CombUnipotent.Analytic.ExpLines
import CombUnipotent.Analytic.LieImages
import CombUnipotent.Analytic.Ratios
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # One-parameter adjoint action and kernel elements -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem adjoint_scalar_op {L : Type*} [ComplexLie L] [FiniteDimensional ℂ L] (x : L) (z : ℂ) :
    LinearMap.toContinuousLinearMap (toEnd ℂ L L (z • x)) = z • LinearMap.toContinuousLinearMap (toEnd ℂ L L x) := by
  apply ContinuousLinearMap.ext
  intro v
  change ⁅z • x, v⁆ = z • ⁅x, v⁆
  exact smul_lie z x v

theorem kernel_line_fixed {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) (hi : Function.Injective A) {k : G} (hk : k ∈ φ.ker) (x : L) :
    D.adj k x = x := by
  apply hi
  apply exp_line_unique E
  have hk' : φ k = 1 := hk
  filter_upwards with z
  rw [← A.map_smul, ← A.map_smul, ← hc _, ← hc _,
    ← (D.adj k).map_smul, D.conjugate, map_mul, map_mul, map_inv, hk']
  simp

theorem line_agreement_kernel {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) (k : G) (x : L) (hk : Commute (φ k) (E.exp (A x))) :
    φ (D.exp (D.adj k x)) = φ (D.exp x) := by
  rw [D.conjugate, map_mul, map_mul, map_inv, hc x, hk.eq, mul_assoc,
    mul_inv_cancel, mul_one]

end BMSZ.Counting.Analytic
