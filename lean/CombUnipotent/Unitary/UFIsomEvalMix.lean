import CombUnipotent.Unitary.UFIsomModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Evaluation carries right multiplication to the scalar column. -/
theorem columnEvaluate_mix (M : Matrix I I ℂ) (v : I → ℂ) (x : I → V) : columnEvaluate v (mixColumns M x) = columnEvaluate (M *ᵥ v) x := by
  classical
  simp only [columnEvaluate, mixColumns, Matrix.mulVec, dotProduct, Finset.smul_sum,
    smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_comm (v i) (M j i)]

end BMSZ.Theory.Paper.JAMS
