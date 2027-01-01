import CombUnipotent.Unitary.UFReadInput
import CombUnipotent.Unitary.UFReadModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set
open scoped Classical Topology InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Real restriction of the input preserves every rank-one map. -/
theorem hilbertInput_real (a : I → ℂ) : ∃ D : V →L[ℝ] PiLp 2 (fun _ : I => V), ∀ w, D w = hilbertInput a w := by
  obtain ⟨D, hD⟩ := hilbertInput_complex (V := V) a
  refine ⟨D.restrictScalars ℝ, ?_⟩
  intro w
  exact hD w

end BMSZ.Theory.Paper.JAMS
