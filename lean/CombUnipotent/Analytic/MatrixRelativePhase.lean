import CombUnipotent.Analytic.MatrixElementaryGeneration
import CombUnipotent.Analytic.MatrixScalarPhases
import CombUnipotent.Analytic.DiagonalLieWeights
import CombUnipotent.Analytic.StandardDiagonalPeriods
import CombUnipotent.Analytic.MatrixDiagonalAction
import CombUnipotent.Analytic.UnitData
import CombUnipotent.Analytic.Transport
import CombUnipotent.Analytic.Ratios

/-! # Detecting the central phase and computing the diagonal defect -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
open scoped Matrix.Norms.Operator

theorem matrix_diagonal_defect {ι : Type*} [Fintype ι] [DecidableEq ι] (d e : ι → ℂ) :
    (↑(neutralDefect (unitData (Matrix ι ι ℂ)) (Matrix.diagonal e) (Matrix.diagonal d)) : Matrix ι ι ℂ) = Matrix.diagonal (fun i => Complex.exp (π * Complex.I * (d i - e i))) := by
  change (↑(unitExp ((π * Complex.I : ℂ) • Matrix.diagonal d) *
    (unitExp ((π * Complex.I : ℂ) • Matrix.diagonal e))⁻¹) : Matrix ι ι ℂ) = _
  rw [← unit_exp_inv, ← neg_smul, Units.val_mul, matrix_diagonal_exponential,
    matrix_diagonal_exponential, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [← Complex.exp_add]
  congr 1
  ring

theorem matrix_neutral_center_entries {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ)
    (hc : neutralExp (unitData (Matrix ι ι ℂ))
    (Matrix.diagonal d) ∈ Subgroup.center ((Matrix ι ι ℂ)ˣ)) :
    ∀ i j, ∃ k : ℤ, d i - d j = 2 * (k : ℂ) := by
  intro i j
  let x := Matrix.single i j (1 : ℂ)
  exact (matrix_adjoint_period_entries d x).mp
    ((fixed_unit_iff _ x).mpr ((unit_adjoint_center_test _).mp hc x))
    i j (by simp [x])

end BMSZ.Counting.Analytic
