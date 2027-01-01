import CombUnipotent.Unitary.UFMatrixEntry
import CombUnipotent.Unitary.UFMatrixFinset
import CombUnipotent.Unitary.UFMatrixModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Kronecker ComplexConjugate InnerProductSpace

variable {K I J : Type} [Group K] [TopologicalSpace K]

/-- The trace is a finite coefficient. -/
theorem finite_coefficient_trace [Fintype I] [DecidableEq I] (T : K → Matrix I I ℂ) (hT : unitaryMatrixAction T) : finiteUnitaryCoefficient (fun k => Matrix.trace (T k)) := by
  exact finite_coefficient_sum (Finset.univ : Finset I) (fun i k => T k i i)
    (fun i => finite_coefficient_entry T hT i i)

end BMSZ.Theory.Paper.JAMS
