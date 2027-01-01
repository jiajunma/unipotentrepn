import CombUnipotent.Unitary.UFMatrixModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Kronecker ComplexConjugate InnerProductSpace

variable {K I J : Type} [Group K] [TopologicalSpace K]

/-- Both unitary identities for a finite action. -/
theorem matrix_action_unitary [Fintype I] [DecidableEq I] (T : K → Matrix I I ℂ) (hT : unitaryMatrixAction T) (k : K) :
    (T k)ᴴ * T k = 1 ∧ T k * (T k)ᴴ = 1 := by
  rcases hT with ⟨h1, hmul, hinv, _⟩
  constructor
  · rw [← hinv k, ← hmul k⁻¹ k, inv_mul_cancel, h1]
  · rw [← hinv k, ← hmul k k⁻¹, mul_inv_cancel, h1]

end BMSZ.Theory.Paper.JAMS
