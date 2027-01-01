import CombUnipotent.Unitary.UFActionCast
import CombUnipotent.Unitary.UFMatrixModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Kronecker ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Scalar normalization for the direct sum of a trace and its conjugate. -/
theorem peak_conjugate_normalization (z : ℂ) (n : ℕ) :
    ((1 / 2 + z.re / (2 * (n : ℝ)) : ℝ) : ℂ) =
      1 / 2 + ((2 * (n : ℂ))⁻¹ * (1 / 2)) * (z + conj z) := by
  rw [peak_scalar_coercion, Complex.add_conj]
  push_cast
  ring

end BMSZ.Theory.Paper.JAMS
