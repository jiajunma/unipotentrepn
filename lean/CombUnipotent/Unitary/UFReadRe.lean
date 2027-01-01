import CombUnipotent.Unitary.UFReadReal
import CombUnipotent.Unitary.UFReadModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set
open scoped Classical Topology InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The scalar test reads the real part of a scalar column. -/
theorem hilbertRead_re (v : I → ℂ) : ∃ A : PiLp 2 (fun _ : I => ℂ) →L[ℝ] ℝ, ∀ x, A x = (hilbertRead v x).re := by
  obtain ⟨A, hA⟩ := hilbertRead_real (V := ℂ) v
  refine ⟨Complex.reCLM.comp A, fun x => ?_⟩
  change (A x).re = (hilbertRead v x).re
  rw [hA x]

end BMSZ.Theory.Paper.JAMS
