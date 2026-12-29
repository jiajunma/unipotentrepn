import CombUnipotent.Analytic.UnitCurveReduction
import CombUnipotent.Analytic.UnitRightSpectrum
import CombUnipotent.Analytic.UnitCurveCalculus
import CombUnipotent.Analytic.UnitParameterSpace
import CombUnipotent.Analytic.DerivativeMaps
import CombUnipotent.Analytic.AlgebraPeriods
import CombUnipotent.Analytic.AlgebraTransport
import CombUnipotent.Analytic.UnitRegularLines

/-! # Complex lines joining units through regular parameters -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem regular_parameter_path {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (x : R)
    (hs : (singularParameters x).Finite) :
    IsPathConnected (singularParameters x)ᶜ := by
  apply Set.Countable.isPathConnected_compl_of_one_lt_rank _ hs.countable
  rw [Complex.rank_real_complex]
  exact Cardinal.one_lt_two

theorem unit_group_path_connected {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] :
    PathConnectedSpace Rˣ := by
  apply unit_space_from_lines
  intro u
  apply regular_line_join u
  have hfin : (singularParameters (1 - (u : R))).Finite :=
    singular_parameters_finite (1 - (u : R)) (fun z hz => singular_parameter_iff _ hz)
  apply Set.Countable.isPathConnected_compl_of_one_lt_rank (E := ℂ)
  all_goals
    first
    | exact hfin.countable
    | (rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)

end BMSZ.Counting.Analytic
