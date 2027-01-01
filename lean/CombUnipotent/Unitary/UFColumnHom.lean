import CombUnipotent.Unitary.UFColumnOne
import CombUnipotent.Unitary.UFColumnMul
import CombUnipotent.Unitary.UFColumnModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical ComplexConjugate InnerProductSpace

variable {K I J Z V H Y : Type} [Group K] [TopologicalSpace K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Package a unitary matrix family as a linear action on columns. -/
theorem matrixColumnAction_hom [Fintype I] [DecidableEq I] (T : K → Matrix I I ℂ) (hT : unitaryMatrixAction T) : ∃ τ : K →* Module.End ℂ (I → ℂ), ∀ k, τ k = matrixColumnAction T k := by
  exact ⟨{ toFun := matrixColumnAction T, map_one' := matrixColumnAction_one T hT, map_mul' := matrixColumnAction_mul T hT }, fun k => rfl⟩

end BMSZ.Theory.Paper.JAMS
