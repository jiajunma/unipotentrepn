import CombUnipotent.Analytic.MatrixGrading
import Mathlib.Topology.Algebra.Group.Matrix

/-! # A continuous correction of the determinant at a chosen coordinate -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap LieModule Filter Topology
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multiply one coordinate by a scalar. No choice of an nth root is needed. -/
def detStep (i : ι) (z : ℂ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun j ↦ if j = i then z else 1

/-- Correct the determinant by rescaling one row. This choice need not commute with conjugation. -/
def specialRow (i : ι) (g : Matrix.GeneralLinearGroup ι ℂ) : Matrix ι ι ℂ :=
  detStep i g.inv.det * g.val

end BMSZ.Counting.Analytic
