import CombUnipotent.Analytic.UnitData
import CombUnipotent.Analytic.UnitPathConnected
import CombUnipotent.Analytic.MatrixGrading
import CombUnipotent.Analytic.LieImages
import CombUnipotent.Analytic.Criterion

/-! # The two by two corner of the regular algebra -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
open scoped Matrix.Norms.Operator

/-- Place an algebra element in the upper left corner and put zero on the other summand. -/
def unitCorner {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (x : R) :
    Matrix (Fin 2) (Fin 2) R :=
  Matrix.diagonal fun i => if i = 0 then x else 0

end BMSZ.Counting.Analytic
