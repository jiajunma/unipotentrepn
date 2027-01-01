import CombUnipotent.Unitary.UFReadModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set
open scoped Classical Topology InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Every evaluation lies in the span of the entries. -/
theorem hilbertRead_span (v : I → ℂ) (x : PiLp 2 (fun _ : I => V)) :
    hilbertRead v x ∈ Submodule.span ℂ (Set.range fun i : I => x i) := by
  simp only [hilbertRead, columnEvaluate]
  apply Submodule.sum_mem
  intro i hi
  exact (Submodule.span ℂ _).smul_mem (v i)
    (Submodule.subset_span ⟨i, rfl⟩)

end BMSZ.Theory.Paper.JAMS
