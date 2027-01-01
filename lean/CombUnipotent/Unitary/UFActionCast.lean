import CombUnipotent.Unitary.UFMatrixModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Kronecker ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Complex lift of the normalized real trace formula. -/
theorem peak_scalar_coercion (z : ℂ) (n : ℕ) :
    ((1 / 2 + z.re / (2 * (n : ℝ)) : ℝ) : ℂ) =
      1 / 2 + (2 * (n : ℂ))⁻¹ * (z.re : ℂ) := by
  push_cast
  ring

end BMSZ.Theory.Paper.JAMS
