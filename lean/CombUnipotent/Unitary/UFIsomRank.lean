import CombUnipotent.Unitary.UFIsomModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Rank one columns evaluate to the linear row times the original vector. -/
theorem columnEvaluate_rank_one (v : I → ℂ) (a : I → ℂ) (w : V) :
    columnEvaluate v (fun i => a i • w) = (∑ i : I, a i * v i) • w := by
  unfold columnEvaluate
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [smul_smul, mul_comm (v i) (a i)]

end BMSZ.Theory.Paper.JAMS
