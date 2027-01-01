import CombUnipotent.Unitary.UFReadInputAdd
import CombUnipotent.Unitary.UFReadInputScale
import CombUnipotent.Unitary.UFReadInputCont
import CombUnipotent.Unitary.UFReadModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set
open scoped Classical Topology InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Rank-one inputs form a continuous complex linear map. -/
theorem hilbertInput_complex (a : I → ℂ)  : ∃ D : V →L[ℂ] PiLp 2 (fun _ : I => V), ∀ w, D w = hilbertInput a w := by
  refine ⟨{ toFun := hilbertInput a, map_add' := by intro w z; exact hilbertInput_add a w z, map_smul' := by intro c w; exact hilbertInput_smul a c w, cont := hilbertInput_continuous a }, ?_⟩
  intro w
  rfl

end BMSZ.Theory.Paper.JAMS
