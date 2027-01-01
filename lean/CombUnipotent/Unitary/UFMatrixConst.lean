import CombUnipotent.Unitary.UFMatrixModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Kronecker ComplexConjugate InnerProductSpace

variable {K I J : Type} [Group K] [TopologicalSpace K]

/-- A constant is a coefficient on the trivial line. -/
theorem finite_coefficient_const (z : ℂ) : finiteUnitaryCoefficient (fun _ : K => z) := by
  refine ⟨Unit, inferInstance, inferInstance, fun _ : K => (1 : Matrix Unit Unit ℂ),
    fun _ => z, fun _ => 1, ?_, ?_⟩
  · refine ⟨rfl, ?_, ?_, ?_⟩
    · intro g h
      simp
    · intro k
      simp
    · intro i j
      exact continuous_const
  · intro k
    simp [matrixTest]

end BMSZ.Theory.Paper.JAMS
