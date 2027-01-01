import CombUnipotent.Unitary.UFReadModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set
open scoped Classical Topology InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Evaluation is homogeneous over the complex numbers. -/
theorem hilbertRead_smul (v : I → ℂ) (c : ℂ) (x : PiLp 2 (fun _ : I => V)) : hilbertRead v (c • x) = c • hilbertRead v x := by
  change (∑ i, v i • (c • x i)) = c • ∑ i, v i • x i
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact smul_comm (v i) c (x i)

end BMSZ.Theory.Paper.JAMS
