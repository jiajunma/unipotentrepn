import CombUnipotent.Unitary.UFReadModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set
open scoped Classical Topology InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Evaluation is additive in a Hilbert column. -/
theorem hilbertRead_add (v : I → ℂ) (x : PiLp 2 (fun _ : I => V)) (y : PiLp 2 (fun _ : I => V)) :
    hilbertRead v (x + y) = hilbertRead v x + hilbertRead v y := by
  change (∑ i, v i • (x + y) i) =
    (∑ i, v i • x i) + ∑ i, v i • y i
  calc
    _ = ∑ i, (v i • x i + v i • y i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show (x + y) i = x i + y i from rfl, smul_add]
    _ = _ := Finset.sum_add_distrib

end BMSZ.Theory.Paper.JAMS
