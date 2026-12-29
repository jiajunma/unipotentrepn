import CombUnipotent.Analytic.UnitCorner

/-! # Completeness for the matrix operator norm -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
open scoped Matrix.Norms.Operator

theorem unit_matrix_complete {R : Type*} [NormedRing R] [CompleteSpace R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] :
    CompleteSpace (Matrix ι ι R) := by
  exact inferInstanceAs (CompleteSpace (ι → ι → R))

end BMSZ.Counting.Analytic
