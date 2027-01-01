import CombUnipotent.Unitary.UFReadAdd
import CombUnipotent.Unitary.UFReadScale
import CombUnipotent.Unitary.UFReadContinuous
import CombUnipotent.Unitary.UFReadModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set
open scoped Classical Topology InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Evaluation is a continuous complex linear map. -/
theorem hilbertRead_complex (v : I → ℂ)  : ∃ A : PiLp 2 (fun _ : I => V) →L[ℂ] V, ∀ x, A x = hilbertRead v x := by
  refine ⟨{ toFun := hilbertRead v
            map_add' := hilbertRead_add v
            map_smul' := hilbertRead_smul v
            cont := hilbertRead_continuous v }, ?_⟩
  intro x
  rfl

end BMSZ.Theory.Paper.JAMS
