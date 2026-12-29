import CombUnipotent.Analytic.SpecialTopology

/-! # The inverse determinant coordinate map -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap LieModule Filter Topology
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A one-coordinate scaling as a unit, with its inverse specified. -/
def detUnitStep (i : ι) (z : ℂˣ) : Matrix.GeneralLinearGroup ι ℂ where
  val := detStep i z.val
  inv := detStep i z.inv
  val_inv := (det_step_mul i z.val z.inv).symm.trans
    ((congrArg (detStep i) z.val_inv).trans (det_step_one i))
  inv_val := (det_step_mul i z.inv z.val).symm.trans
    ((congrArg (detStep i) z.inv_val).trans (det_step_one i))

/-- Recover an invertible matrix from a determinant-one matrix and a determinant. -/
def detRecover (i : ι) (q : Matrix.SpecialLinearGroup ι ℂ × ℂˣ) :
    Matrix.GeneralLinearGroup ι ℂ :=
  detUnitStep i q.2 * Matrix.SpecialLinearGroup.toGL q.1

end BMSZ.Counting.Analytic
