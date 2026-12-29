import CombUnipotent.Analytic.MatrixReference
import CombUnipotent.Analytic.MatrixGradingChain
import CombUnipotent.Analytic.MatrixPrincipalSign
import CombUnipotent.Analytic.MatrixShiftedCoordinates
import CombUnipotent.Analytic.UnitEquations
import CombUnipotent.Analytic.UnitGeneration
import CombUnipotent.Analytic.Orbit

/-! # The integral and even lattices for the standard matrix grading -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
open scoped Matrix.Norms.Operator

theorem matrix_principal_unit {n : ℕ} :
    neutralExp (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n) = (-1 : (Matrix (Fin n) (Fin n) ℂ)ˣ) ^ (n + 1) := by
  apply Units.ext
  change (↑(unitExp ((π * Complex.I : ℂ) • matrixPrincipal n)) :
    Matrix (Fin n) (Fin n) ℂ) = _
  rw [matrix_principal_value, map_pow, map_neg, map_one]
  simp [Units.val_pow_eq_pow_val]

theorem matrix_diagonal_integral {n : ℕ} (d : Fin n → ℂ) :
    AnalyticallyIntegral (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n) (Matrix.diagonal d) ↔ ∀ i, ∃ k : ℤ, d i = ((n : ℂ) - 1) / 2 + k := by
  unfold AnalyticallyIntegral
  rw [and_iff_right (matrix_diagonal_semisimple d)]
  change unitExp ((2 * π * Complex.I : ℂ) • Matrix.diagonal d) =
    unitExp ((π * Complex.I : ℂ) • matrixPrincipal n) ↔ _
  rw [Units.ext_iff, matrix_principal_value, ← matrix_length_sign n]
  exact matrix_scalar_half_period d ((n : ℂ) - 1)

theorem matrix_diagonal_even {n : ℕ} (d : Fin n → ℂ) :
    AnalyticallyEven (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n) (Matrix.diagonal d) ↔ ∀ i, ∃ k : ℤ, d i - ((n : ℂ) - 1) = 2 * (k : ℂ) := by
  rw [analytic_equation (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n)
    (matrix_diagonal_semisimple d)]
  change (unitExp ((π * Complex.I : ℂ) • Matrix.diagonal d) =
      unitExp ((π * Complex.I : ℂ) • matrixPrincipal n)) ↔
    ∀ i, ∃ k : ℤ, d i - ((n : ℂ) - 1) = 2 * (k : ℂ)
  rw [Units.ext_iff, matrix_principal_value, ← matrix_length_sign n]
  exact matrix_diagonal_scalar_iff d ((n : ℂ) - 1)

end BMSZ.Counting.Analytic
