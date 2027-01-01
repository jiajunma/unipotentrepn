import CombUnipotent.Unitary.UFMatrixModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Kronecker ComplexConjugate InnerProductSpace

variable {K I J : Type} [Group K] [TopologicalSpace K]

/-- Entrywise conjugation fixes the identity matrix. -/
theorem matrix_conj_one [DecidableEq I] : (1 : Matrix I I ℂ).map (conj : ℂ →+* ℂ) = 1 := by
  exact Matrix.map_one (conj : ℂ →+* ℂ) (map_zero _) (map_one _)

end BMSZ.Theory.Paper.JAMS
