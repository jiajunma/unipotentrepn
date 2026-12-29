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

end BMSZ.Counting.Analytic
