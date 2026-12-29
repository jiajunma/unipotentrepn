import CombUnipotent.Analytic.UnitData
import CombUnipotent.Analytic.UnitCurveIntegration
import CombUnipotent.Analytic.UnitPathConnected
import CombUnipotent.Analytic.ExpLines
import CombUnipotent.Analytic.Criterion
import CombUnipotent.Analytic.Transport
import CombUnipotent.Analytic.Ratios
import CombUnipotent.Analytic.DifferentialComparison

/-! # Generation and compatible maps of algebras -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem unit_exponential_generation {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] :
    Subgroup.closure (Set.range (unitExp : R → Rˣ)) = ⊤ := by
  letI : PathConnectedSpace Rˣ := unit_group_path_connected (R := R)
  exact exponential_generation (unitData R)

theorem unit_hom_generated_ext {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S]
    (φ ψ : Rˣ →* Sˣ) (he : ∀ x : R, φ (unitExp x) = ψ (unitExp x)) :
    φ = ψ := by
  letI : PathConnectedSpace Rˣ := unit_group_path_connected (R := R)
  exact hom_ext_exp (unitData R) φ ψ he

theorem unit_algebra_compatible {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S]
    [FiniteDimensional ℂ S] (f : R →ₐ[ℂ] S) :
    ExpCompatible (unitData R) (unitData S) (Units.map f.toMonoidHom) f.toLinearMap := by
  intro x
  exact unit_exp_hom f f.toLinearMap.continuous_of_finiteDimensional x

theorem unit_algebra_period_reflection {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] [FiniteDimensional ℂ R] {S : Type*} [NormedRing S] [NormedAlgebra ℂ S]
    [CompleteSpace S] [FiniteDimensional ℂ S] (f : R →ₐ[ℂ] S) (hi : Function.Injective f) (x y : R) :
    unitExp (f x) = unitExp (f y) ↔ unitExp x = unitExp y := by
  have hc : Continuous f := f.toLinearMap.continuous_of_finiteDimensional
  rw [← unit_exp_hom f hc, ← unit_exp_hom f hc]
  constructor
  · intro h
    apply Units.ext
    apply hi
    exact congrArg Units.val h
  · intro h
    exact congrArg (Units.map f.toMonoidHom) h

end BMSZ.Counting.Analytic
