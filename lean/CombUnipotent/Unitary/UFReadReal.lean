import CombUnipotent.Unitary.UFReadComplex
import CombUnipotent.Unitary.UFReadModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set
open scoped Classical Topology InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Real restriction of the evaluation preserves its values. -/
theorem hilbertRead_real (v : I → ℂ) :
    ∃ A : PiLp 2 (fun _ : I => V) →L[ℝ] V, ∀ x, A x = hilbertRead v x := by
  obtain ⟨A, hA⟩ := hilbertRead_complex (V := V) v
  refine ⟨A.restrictScalars ℝ, fun x => ?_⟩
  exact hA x

end BMSZ.Theory.Paper.JAMS
