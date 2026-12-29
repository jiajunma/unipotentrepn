import CombUnipotent.Analytic.SpecialRow
import CombUnipotent.Analytic.UnitPathConnected

/-! # Separating one determinant coordinate in the unit group -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap LieModule Filter Topology
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A continuous retraction, with a chosen row as the determinant coordinate. -/
def specialRetract (i : ι) (g : Matrix.GeneralLinearGroup ι ℂ) :
    Matrix.SpecialLinearGroup ι ℂ :=
  ⟨specialRow i g, special_row_det i g⟩

/-- The forward coordinates on GL. This is a map of spaces. -/
def detCoordinates (i : ι) (g : Matrix.GeneralLinearGroup ι ℂ) :
    Matrix.SpecialLinearGroup ι ℂ × ℂˣ :=
  (specialRetract i g, Matrix.GeneralLinearGroup.det g)

end BMSZ.Counting.Analytic
