import CombUnipotent.Unitary.UFReadModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set
open scoped Classical Topology InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The rank-one input is additive. -/
theorem hilbertInput_add (a : I → ℂ) (w : V) (z : V) :
    hilbertInput a (w + z) = hilbertInput a w + hilbertInput a z := by
  apply PiLp.ext
  intro i
  exact smul_add (a i) w z

end BMSZ.Theory.Paper.JAMS
