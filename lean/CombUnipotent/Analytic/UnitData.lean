import CombUnipotent.Analytic.UnitAnalyticAction

/-! # The unit group model of the comparison interface -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

/-- Exponential comparison data for the units of a finite-dimensional complex algebra. -/
def unitData (R : Type*) [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] : ExpData Rˣ R where
  adj := unitAdj R
  bracket := adjoint_unit_bracket
  exp := unitExp
  continuous_exp := unit_exp_continuous
  exp_zero := unit_exp_zero
  chart := unit_exp_chart
  full := unit_exp_full
  conjugate := unit_exp_conjugate
  adj_exp := exp_commutator_apply

end BMSZ.Counting.Analytic
