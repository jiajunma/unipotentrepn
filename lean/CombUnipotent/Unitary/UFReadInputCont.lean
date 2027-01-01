import CombUnipotent.Unitary.UFReadModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set
open scoped Classical Topology InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The rank-one input depends continuously on the vector. -/
theorem hilbertInput_continuous (a : I → ℂ) : Continuous (fun w : V => hilbertInput a w) := by
  have h : Continuous (fun w : V => fun i : I => a i • w) :=
    continuous_pi fun i => continuous_const.smul continuous_id
  exact (PiLp.continuous_toLp 2 (fun _ : I => V)).comp h

end BMSZ.Theory.Paper.JAMS
