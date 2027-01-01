import CombUnipotent.Unitary.UFColumnRow
import CombUnipotent.Unitary.UFColumnModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical ComplexConjugate InnerProductSpace

variable {K I J Z V H Y : Type} [Group K] [TopologicalSpace K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Column evaluation recovers the matrix test. -/
theorem matrixColumnAction_test [Fintype I] (T : K → Matrix I I ℂ) (a : I → ℂ) (v : I → ℂ) (k : K) : matrixRow a (matrixColumnAction T k v) = matrixTest a (T k) v := by
  rw [matrixRow_eval]
  simp only [matrixColumnAction, Matrix.mulVecLin_apply, matrixTest, Matrix.mulVec, dotProduct]

end BMSZ.Theory.Paper.JAMS
