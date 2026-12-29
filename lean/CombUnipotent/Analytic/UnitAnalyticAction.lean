import CombUnipotent.Analytic.UnitCurveReduction
import CombUnipotent.Analytic.UnitRightSpectrum
import CombUnipotent.Analytic.UnitCurveCalculus
import CombUnipotent.Analytic.UnitParameterSpace
import CombUnipotent.Analytic.DerivativeMaps
import CombUnipotent.Analytic.AlgebraPeriods
import CombUnipotent.Analytic.AlgebraTransport
import CombUnipotent.Analytic.UnitRegularLines

/-! # The differential of conjugation and its exponential -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem exp_commutator_apply {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] (x v : R) :
    unitAdj R (unitExp x) v = NormedSpace.exp (LinearMap.toContinuousLinearMap (toEnd ℂ R R x)) v := by
  rw [commutator_operator, regular_exponential_split]
  change NormedSpace.exp x * v * NormedSpace.exp (-x) =
    NormedSpace.exp (leftOp x) (NormedSpace.exp (rightOp (-x)) v)
  rw [exp_leftOp_apply, exp_rightOp_apply]
  exact mul_assoc _ _ _

theorem unit_center_exponential_lines {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] (u : Rˣ) :
    u ∈ Subgroup.center Rˣ ↔ ∀ x : R, Commute u (unitExp x) := by
  constructor
  · intro hu x
    first
    | exact (Subgroup.mem_center_iff.mp hu (unitExp x)).symm
    | exact Subgroup.mem_center_iff.mp hu (unitExp x)
  · intro h
    rw [unit_adjoint_center_test]
    intro x
    rw [← fixed_unit_iff]
    apply unit_exp_line_unique
    refine Filter.Eventually.of_forall (fun t => ?_)
    rw [← map_smul, unit_exp_conjugate]
    have hc := h (t • x)
    rw [hc.eq]
    simp [mul_assoc]

end BMSZ.Counting.Analytic
