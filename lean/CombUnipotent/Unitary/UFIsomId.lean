import CombUnipotent.Unitary.UFIsomApply
import CombUnipotent.Unitary.UFIsomOne
import CombUnipotent.Unitary.UFIsomModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The identity acts identically on all columns. -/
theorem hilbertColumnAction_one (T : K → Matrix I I ℂ) (U : K →* (V ≃ₗᵢ[ℂ] V)) (h : unitaryMatrixAction T) (x : PiLp 2 (fun _ : I => V)) : hilbertColumnAction T U 1 x = x := by
  apply PiLp.ext
  intro i
  rw [hilbertColumnAction_apply, inv_one, h.1, mixColumns_one, map_one]
  rfl

end BMSZ.Theory.Paper.JAMS
