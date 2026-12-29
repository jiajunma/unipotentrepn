import CombUnipotent.Analytic.MatrixElementaryGeneration
import CombUnipotent.Analytic.MatrixScalarPhases
import CombUnipotent.Analytic.DiagonalLieWeights
import CombUnipotent.Analytic.StandardDiagonalPeriods
import CombUnipotent.Analytic.MatrixDiagonalAction
import CombUnipotent.Analytic.UnitData
import CombUnipotent.Analytic.Transport
import CombUnipotent.Analytic.Ratios

/-! # Generators along the standard grading and its adjacent variants -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
open scoped Matrix.Norms.Operator

end BMSZ.Counting.Analytic
