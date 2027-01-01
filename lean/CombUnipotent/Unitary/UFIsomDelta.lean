import CombUnipotent.Unitary.UFIsomModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The coefficient of a mixed pair of rows is a Kronecker delta. -/
theorem mixColumns_delta (M : Matrix I I ℂ) (h : M * Mᴴ = 1) (j l : I) : (∑ i : I, conj (M j i) * M l i) = if l = j then (1 : ℂ) else 0 := by
  have h' := congrArg (fun P : Matrix I I ℂ => P l j) h
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Matrix.one_apply, mul_comm] using h'

end BMSZ.Theory.Paper.JAMS
