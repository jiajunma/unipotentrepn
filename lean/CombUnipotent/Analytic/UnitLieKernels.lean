import CombUnipotent.Analytic.UnitExponentialComparison
import CombUnipotent.Analytic.ComparisonCenter
import CombUnipotent.Analytic.AdjointComparison
import CombUnipotent.Analytic.DifferentialComparison

/-! # Kernels and images of unit group differentials -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem unit_hom_surjective {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S]
    [FiniteDimensional ℂ S] (φ : Rˣ →* Sˣ) (A : R →L[ℂ] S) (h : UnitDerivative φ A)
    (ha : Function.Surjective A) :
    Function.Surjective φ := by
  letI : PathConnectedSpace Sˣ := unit_group_path_connected (R := S)
  have hc : ExpCompatible (unitData R) (unitData S) φ A.toLinearMap := unit_hom_exp φ A h
  exact compatible_surjective (unitData R) (unitData S) φ A.toLinearMap hc ha

theorem unit_hom_kernel_central {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S]
    [FiniteDimensional ℂ S] (φ : Rˣ →* Sˣ) (A : R →L[ℂ] S) (h : UnitDerivative φ A)
    (ha : Function.Injective A) :
    φ.ker ≤ Subgroup.center Rˣ := by
  letI : PathConnectedSpace Rˣ := unit_group_path_connected (R := R)
  have hc : ExpCompatible (unitData R) (unitData S) φ A.toLinearMap := unit_hom_exp φ A h
  exact compatible_kernel_central (unitData R) (unitData S) φ A.toLinearMap hc ha

theorem unit_hom_kernel_lines {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S]
    [FiniteDimensional ℂ S] (φ : Rˣ →* Sˣ) (A : R →L[ℂ] S) (h : UnitDerivative φ A) (x : R) :
    A x = 0 ↔ ∀ᶠ t : ℂ in 𝓝 0, unitExp (t • x) ∈ φ.ker := by
  have hc : ExpCompatible (unitData R) (unitData S) φ A.toLinearMap :=
    unit_hom_exp φ A h
  exact compatible_kernel_lines (unitData R) (unitData S) φ A.toLinearMap hc x

end BMSZ.Counting.Analytic
