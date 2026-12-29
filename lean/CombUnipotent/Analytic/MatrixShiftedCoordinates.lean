import CombUnipotent.Analytic.MatrixDiagonalAction
import CombUnipotent.Analytic.DiagonalLieWeights
import CombUnipotent.Analytic.StandardDiagonalPeriods
import CombUnipotent.Analytic.DerivativeMaps

/-! # The scalar and half-integral lattices of a diagonal -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
open scoped Matrix.Norms.Operator

theorem matrix_even_weight_center {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ)
    (h : ∀ i j, ∃ k : ℤ, d i - d j = 2 * (k : ℂ)) :
    unitExp ((π * Complex.I : ℂ) • Matrix.diagonal d) ∈ Subgroup.center ((Matrix ι ι ℂ)ˣ) := by
  apply (unit_adjoint_center_test _).mpr
  intro x
  apply (fixed_unit_iff _ x).mp
  apply (matrix_adjoint_period_entries d x).mpr
  exact fun i j _ => h i j

end BMSZ.Counting.Analytic
