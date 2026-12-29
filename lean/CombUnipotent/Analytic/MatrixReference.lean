import CombUnipotent.Analytic.MatrixElementaryGeneration
import CombUnipotent.Analytic.MatrixScalarPhases
import CombUnipotent.Analytic.DiagonalLieWeights
import CombUnipotent.Analytic.StandardDiagonalPeriods
import CombUnipotent.Analytic.MatrixDiagonalAction
import CombUnipotent.Analytic.UnitData
import CombUnipotent.Analytic.Transport
import CombUnipotent.Analytic.Ratios

/-! # Principal shifts and the diagonal period lattice -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
open scoped Matrix.Norms.Operator

theorem matrix_principal_trace {n : ℕ} :
    Matrix.trace (matrixPrincipal n) = 0 := by
  classical
  unfold matrixPrincipal
  rw [Matrix.trace_diagonal]
  have hsum :
      (∑ i : Fin n, standardDiagonal n i) =
        ∑ i : Fin n, standardDiagonal n i.rev := by
    simpa using
      (Equiv.sum_comp (Fin.revPerm (n := n)) (standardDiagonal n)).symm
  have hneg :
      (∑ i : Fin n, standardDiagonal n i.rev) =
        -(∑ i : Fin n, standardDiagonal n i) := by
    calc
      _ = ∑ i : Fin n, -standardDiagonal n i := by
        apply Finset.sum_congr rfl
        intro i hi
        exact matrix_standard_opposite i
      _ = _ := by
        rw [Finset.sum_neg_distrib]
  let S : ℂ := ∑ i : Fin n, standardDiagonal n i
  have hS : S = -S := by
    dsimp [S]
    exact hsum.trans hneg
  change S = 0
  have hadd : S + S = 0 := by
    calc
      S + S = -S + S := congrArg (fun t : ℂ => t + S) hS
      _ = 0 := neg_add_cancel S
  have hmul : (2 : ℂ) * S = 0 := by
    rw [two_mul]
    exact hadd
  exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)

theorem matrix_principal_half_shift {n : ℕ} (i : Fin n) :
    ∃ k : ℤ, standardDiagonal n i / 2 = ((n : ℂ) - 1) / 2 + k := by
  refine ⟨-(i.val : ℤ), ?_⟩
  unfold standardDiagonal
  push_cast
  ring

theorem matrix_diagonal_neutral_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (d e : ι → ℂ) :
    neutralExp (unitData (Matrix ι ι ℂ)) (Matrix.diagonal d) = neutralExp (unitData (Matrix ι ι ℂ)) (Matrix.diagonal e) ↔ ∀ i, ∃ k : ℤ, d i - e i = 2 * (k : ℂ) := by
  change unitExp ((π * Complex.I : ℂ) • Matrix.diagonal d) =
      unitExp ((π * Complex.I : ℂ) • Matrix.diagonal e) ↔ _
  rw [Units.ext_iff, matrix_diagonal_exponential, matrix_diagonal_exponential,
    Matrix.diagonal_injective.eq_iff, funext_iff]
  constructor
  · intro h i
    exact (matrix_phase_difference (d i) (e i)).mp (h i)
  · intro h i
    exact (matrix_phase_difference (d i) (e i)).mpr (h i)

theorem matrix_diagonal_period_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (d e : ι → ℂ) :
    unitExp (Matrix.diagonal d) = unitExp (Matrix.diagonal e) ↔ ∀ i, ∃ n : ℤ, d i = e i + n * (2 * π * Complex.I) := by
  rw [Units.ext_iff]
  change NormedSpace.exp (Matrix.diagonal d) =
    NormedSpace.exp (Matrix.diagonal e) ↔ _
  rw [Matrix.exp_diagonal, Matrix.exp_diagonal,
    Matrix.diagonal_injective.eq_iff, funext_iff]
  simp only [Pi.coe_exp, Function.comp_apply, ← Complex.exp_eq_exp_ℂ,
    Complex.exp_eq_exp_iff_exists_int]

end BMSZ.Counting.Analytic
