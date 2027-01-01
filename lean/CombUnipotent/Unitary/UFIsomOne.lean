import CombUnipotent.Unitary.UFIsomModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Mixing by the identity returns the original column. -/
theorem mixColumns_one (x : I → V) (i : I) : mixColumns (1 : Matrix I I ℂ) x i = x i := by
  classical
  unfold mixColumns
  rw [Finset.sum_eq_single i]
  · simp [Matrix.one_apply]
  · intro j _ hji
    simp [Matrix.one_apply, hji]
  · simp

end BMSZ.Theory.Paper.JAMS
