import CombUnipotent.Unitary.UFReadModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set
open scoped Classical Topology InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Evaluation is continuous in the Hilbert sum topology. -/
theorem hilbertRead_continuous (v : I → ℂ) :
    Continuous (fun x : PiLp 2 (fun _ : I => V) => hilbertRead v x) := by
  unfold hilbertRead columnEvaluate
  refine continuous_finsetSum Finset.univ ?_
  intro i _
  exact continuous_const.smul (PiLp.continuous_apply 2 (fun _ : I => V) i)

end BMSZ.Theory.Paper.JAMS
