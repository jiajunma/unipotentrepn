import CombUnipotent.Unitary.UFColumnModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical ComplexConjugate InnerProductSpace

variable {K I J Z V H Y : Type} [Group K] [TopologicalSpace K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The matrix column action preserves products. -/
theorem matrixColumnAction_mul [Fintype I] [DecidableEq I] (T : K → Matrix I I ℂ) (hT : unitaryMatrixAction T) (g h : K) : matrixColumnAction T (g * h) = matrixColumnAction T g * matrixColumnAction T h := by
  unfold matrixColumnAction
  rw [hT.2.1 g h]
  exact Matrix.mulVecLin_mul _ _

end BMSZ.Theory.Paper.JAMS
