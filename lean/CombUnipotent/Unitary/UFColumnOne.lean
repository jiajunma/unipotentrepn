import CombUnipotent.Unitary.UFColumnModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical ComplexConjugate InnerProductSpace

variable {K I J Z V H Y : Type} [Group K] [TopologicalSpace K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The matrix column action preserves one. -/
theorem matrixColumnAction_one [Fintype I] [DecidableEq I] (T : K → Matrix I I ℂ) (hT : unitaryMatrixAction T) : matrixColumnAction T 1 = 1 := by
  unfold matrixColumnAction
  rw [hT.1]
  exact Matrix.mulVecLin_one

end BMSZ.Theory.Paper.JAMS
