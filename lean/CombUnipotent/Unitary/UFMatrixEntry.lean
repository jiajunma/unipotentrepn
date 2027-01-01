import CombUnipotent.Unitary.UFMatrixModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Kronecker ComplexConjugate InnerProductSpace

variable {K I J : Type} [Group K] [TopologicalSpace K]

/-- Each entry of the action is a coefficient. -/
theorem finite_coefficient_entry [Fintype I] [DecidableEq I] (T : K → Matrix I I ℂ) (hT : unitaryMatrixAction T) (i j : I) : finiteUnitaryCoefficient (fun k => T k i j) := by
  refine ⟨I, inferInstance, inferInstance, T,
    (fun r => if r = i then (1 : ℂ) else 0),
    (fun c => if c = j then (1 : ℂ) else 0), hT, fun k => ?_⟩
  simp [matrixTest, mul_ite, ite_mul]

end BMSZ.Theory.Paper.JAMS
