import CombUnipotent.Unitary.UFIsomPair
import CombUnipotent.Unitary.UFIsomModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Conjugation preserves the Hilbert norm. -/
theorem hilbertColumnAction_norm (T : K → Matrix I I ℂ) (U : K →* (V ≃ₗᵢ[ℂ] V)) (h : unitaryMatrixAction T) (k : K) (x : PiLp 2 (fun _ : I => V)) : ‖hilbertColumnAction T U k x‖ = ‖x‖ := by
  simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  rw [hilbertColumnAction_inner T U h k x x]

end BMSZ.Theory.Paper.JAMS
