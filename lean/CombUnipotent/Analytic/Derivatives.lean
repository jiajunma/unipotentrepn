import CombUnipotent.Analytic.AdjointComparison
import CombUnipotent.Analytic.AdLines
import CombUnipotent.Analytic.DefectComparison
import CombUnipotent.Analytic.TripleComparison

/-! # Infinitesimal rigidity and derivatives of adjoint curves -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem local_infinitesimal_unique {L : Type*} [ComplexLie L] {H : Type*} [Group H]
    [TopologicalSpace H] {M : Type*} [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M)
    (A B : L →ₗ[ℂ] M) (he : ∀ᶠ x in 𝓝 (0 : L), E.exp (A x) = E.exp (B x)) :
    A = B := by
  apply LinearMap.ext
  intro x
  apply exp_line_unique E
  have hc : Continuous (fun z : ℂ => z • x) := by fun_prop
  have ht : Tendsto (fun z : ℂ => z • x) (𝓝 (0 : ℂ)) (𝓝 (0 : L)) := by
    simpa only [zero_smul] using hc.tendsto (0 : ℂ)
  simpa only [map_smul] using ht.eventually he

theorem pullback_principal_ratio {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H]
    [TopologicalSpace H] {M : Type*} [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M)
    (φ : G →* H) (A : L →ₗ[ℂ] M) (hc : ExpCompatible D E φ A) {p q : L}
    (hpq : neutralDefect D p q ∈ φ.ker) (x : M) :
    AnalyticallyIntegral E (A p) x ↔ AnalyticallyIntegral E (A q) x := by
  have h : φ (neutralExp D q) = φ (neutralExp D p) := by
    change φ (neutralExp D q * (neutralExp D p)⁻¹) = 1 at hpq
    rw [map_mul, map_inv, mul_inv_eq_one] at hpq
    exact hpq
  have he (y : L) : φ (neutralExp D y) = neutralExp E (A y) := by
    unfold neutralExp
    rw [hc _, map_smul]
  rw [he q, he p] at h
  unfold AnalyticallyIntegral
  rw [h]

theorem adjoint_comm_derivative {L : Type*} [ComplexLie L] [FiniteDimensional ℂ L] (x v : L) :
    HasDerivAt (fun t : ℂ => NormedSpace.exp (t • LinearMap.toContinuousLinearMap (toEnd ℂ L L x)) v) ⁅x, v⁆ 0 := by
  letI : CompleteSpace L := FiniteDimensional.complete ℂ L
  let T : L →L[ℂ] L := LinearMap.toContinuousLinearMap (toEnd ℂ L L x)
  have hd := (hasDerivAt_exp_smul_const T (0 : ℂ)).clm_apply (hasDerivAt_const (0 : ℂ) v)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul, map_zero, add_zero] at hd
  exact hd

theorem adjoint_curve_deriv {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) (x v : L) (t : ℂ) :
    HasDerivAt (fun z : ℂ => D.adj (D.exp (z • x)) v) ⁅x, D.adj (D.exp (t • x)) v⁆ t := by
  letI : CompleteSpace L := FiniteDimensional.complete ℂ L
  let T : L →L[ℂ] L := LinearMap.toContinuousLinearMap (toEnd ℂ L L x)
  have h (z : ℂ) :
      D.adj (D.exp (z • x)) v = NormedSpace.exp (z • T) v := by
    rw [D.adj_exp]
    have he : LinearMap.toContinuousLinearMap (toEnd ℂ L L (z • x)) = z • T := by
      apply ContinuousLinearMap.ext
      intro y
      change ⁅z • x, y⁆ = z • ⁅x, y⁆
      exact smul_lie z x y
    rw [he]
  rw [funext h, h t]
  have hd := (hasDerivAt_exp_smul_const' T t).clm_apply (hasDerivAt_const t v)
  simp only [map_zero, add_zero] at hd
  exact hd

end BMSZ.Counting.Analytic
