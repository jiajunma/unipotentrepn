import CombUnipotent.Unitary.UFIsomModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The inverse matrix has orthonormal rows. -/
theorem unitaryMatrixAction_inv_mul_adjoint (T : K → Matrix I I ℂ) (h : unitaryMatrixAction T) (k : K) :
    T k⁻¹ * (T k⁻¹)ᴴ = 1 := by
  rw [← h.2.2.1 (k⁻¹), inv_inv, ← h.2.1, inv_mul_cancel, h.1]

end BMSZ.Theory.Paper.JAMS
