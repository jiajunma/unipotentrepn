import CombUnipotent.Analytic.UnitCornerExponential
import CombUnipotent.Analytic.UnitNeutralTests
import CombUnipotent.Analytic.CornerLieMap
import CombUnipotent.Analytic.MatrixAutomorphismSign
import CombUnipotent.Analytic.QuotientOrbits
import CombUnipotent.Analytic.CentralDescent

/-! # The neutral exponential of a triple squares to one -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
open scoped Matrix.Norms.Operator

theorem unit_neutral_square {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] {x e f : R} (t : Triple x e f) :
    neutralExp (unitData R) x ^ 2 = 1 := by
  letI : @CompleteSpace (Matrix (Fin 2) (Fin 2) R) (Matrix.linftyOpNormedRing.toMetricSpace.toUniformSpace) := unit_matrix_complete
  have hc : unitExp ((π * Complex.I : ℂ) • unitCorner x) ^ 2 ∈ Subgroup.center ((Matrix (Fin 2) (Fin 2) R)ˣ) :=
    unit_neutral_square_center (R := Matrix (Fin 2) (Fin 2) R) (map_triple (unitCornerLie R) t)
  have h := unit_corner_square_test
    (unitExp ((π * Complex.I : ℂ) • unitCorner x))
    (NormedSpace.exp ((π * Complex.I : ℂ) • x))
    (unit_corner_exp (π * Complex.I) x) hc
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact h

end BMSZ.Counting.Analytic
