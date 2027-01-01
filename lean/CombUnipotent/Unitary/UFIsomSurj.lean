import CombUnipotent.Unitary.UFIsomId
import CombUnipotent.Unitary.UFIsomComp
import CombUnipotent.Unitary.UFIsomModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The inverse group element supplies every preimage. -/
theorem hilbertColumnAction_surjective (T : K → Matrix I I ℂ) (U : K →* (V ≃ₗᵢ[ℂ] V)) (h : unitaryMatrixAction T) (k : K) : Function.Surjective (hilbertColumnAction T U k) := by
  intro y
  refine ⟨hilbertColumnAction T U k⁻¹ y, ?_⟩
  rw [← hilbertColumnAction_mul T U h, mul_inv_cancel]
  exact hilbertColumnAction_one T U h y

end BMSZ.Theory.Paper.JAMS
