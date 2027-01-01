import CombUnipotent.Unitary.UFReadModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set
open scoped Classical Topology InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A translated scalar vector tests a rank-one column by the matrix coefficient. -/
theorem hilbertRead_row (a : I → ℂ) (v : I → ℂ) (M : Matrix I I ℂ) (w : V) : hilbertRead (M *ᵥ v) (hilbertInput a w) = matrixTest a M v • w := by
  change columnEvaluate (M *ᵥ v) (fun i => a i • w) = matrixTest a M v • w
  rw [columnEvaluate_rank_one]
  simp [matrixTest, Matrix.mulVec, dotProduct, mul_comm]

end BMSZ.Theory.Paper.JAMS
