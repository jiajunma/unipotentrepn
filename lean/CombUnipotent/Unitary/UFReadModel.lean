import CombUnipotent.Unitary.UFIsomGroup
import CombUnipotent.Unitary.UFIsomEval
import CombUnipotent.Unitary.UFIsomRank
import CombUnipotent.Unitary.UFOrbitFixed

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set
open scoped Classical Topology InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Evaluation on an actual Hilbert column at a scalar vector. -/
def hilbertRead (v : I → ℂ) (x : PiLp 2 (fun _ : I => V)) : V :=
  columnEvaluate v (fun i => x i)

/-- The rank-one input determined by the same row in each summand. -/
def hilbertInput (a : I → ℂ) (w : V) : PiLp 2 (fun _ : I => V) :=
  WithLp.toLp 2 (fun i => a i • w)

end BMSZ.Theory.Paper.JAMS
