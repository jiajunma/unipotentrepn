import CombUnipotent.Analytic.RestrictionSeries
import CombUnipotent.Analytic.SpecialRetractionLaws
import CombUnipotent.Analytic.SpecialConjugation
import CombUnipotent.Analytic.UnitAnalyticAction

/-! # Restriction, retraction and the adjoint exponential -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap LieModule Filter Topology
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] BMSZ.Counting.Analytic.restrictedComplexLie

theorem lie_map_exp_adjoint {L : Type*} [ComplexLie L] [FiniteDimensional ℂ L] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (A : L →ₗ⁅ℂ⁆ M) (x v : L) :
    A (NormedSpace.exp (LinearMap.toContinuousLinearMap (toEnd ℂ L L x)) v) = NormedSpace.exp
      (LinearMap.toContinuousLinearMap (toEnd ℂ M M (A x))) (A v) := by
  have h := adjoint_series_map A x v
  simp only [lie_map_adjoint_power] at h
  exact h.unique (adjoint_series_apply (A x) (A v))

theorem lie_map_exp_fixed {L : Type*} [ComplexLie L] [FiniteDimensional ℂ L] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (A : L →ₗ⁅ℂ⁆ M) (x v : L) (hv : A v = 0) :
    A (NormedSpace.exp (LinearMap.toContinuousLinearMap (toEnd ℂ L L x)) v) = 0 := by
  obtain h := adjoint_series_map A x v
  simp only [lie_map_adjoint_power, hv, map_zero, smul_zero] at h
  exact h.unique hasSum_zero

theorem lie_subalgebra_exp_stable {L : Type*} [ComplexLie L] [FiniteDimensional ℂ L] (S :
    LieSubalgebra ℂ L) (x v : S) :
    NormedSpace.exp (LinearMap.toContinuousLinearMap (toEnd ℂ L L (S.incl x))) (S.incl v) ∈ S := by
  have h := adjoint_series_map S.incl x v
  simp only [lie_map_adjoint_power] at h
  have heq := (h.unique (adjoint_series_apply (S.incl x) (S.incl v))).symm
  rw [heq]
  exact (NormedSpace.exp (LinearMap.toContinuousLinearMap (toEnd ℂ S S x)) v).property

theorem special_proj_triple {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {h e f : Matrix ι
    ι ℂ} (t : Triple h e f) :
    Triple (specialProj h) (specialProj e) (specialProj f) ∧ specialIncl (specialProj e) = e := by
  refine ⟨map_triple specialProj t, ?_⟩
  rw [special_incl_proj]
  exact trace_free_of_trace_zero (matrix_raising_trace t)

end BMSZ.Counting.Analytic
