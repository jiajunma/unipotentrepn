import CombUnipotent.Unitary.UFIsomModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Evaluation commutes with a fixed linear isometry of the column values. -/
theorem columnEvaluate_map (L : V ≃ₗᵢ[ℂ] V) (v : I → ℂ) (x : I → V) :
    columnEvaluate v (fun i => L (x i)) = L (columnEvaluate v x) := by
  simp only [columnEvaluate, map_sum, map_smul]

end BMSZ.Theory.Paper.JAMS
