import CombUnipotent.Unitary.UFReadModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set
open scoped Classical Topology InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The rank-one input is complex homogeneous. -/
theorem hilbertInput_smul (a : I → ℂ) (c : ℂ) (w : V) : hilbertInput a (c • w) = c • hilbertInput a w := by
  apply PiLp.ext
  intro i
  change a i • (c • w) = c • (a i • w)
  exact smul_comm (a i) c w

end BMSZ.Theory.Paper.JAMS
