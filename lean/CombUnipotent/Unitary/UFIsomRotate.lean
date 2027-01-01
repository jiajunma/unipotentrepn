import CombUnipotent.Unitary.UFIsomModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- In a finite triple sum the first index can be taken last. -/
theorem mixColumns_rotate (f : I → I → I → ℂ) :
    (∑ i : I, ∑ j : I, ∑ l : I, f i j l) = ∑ j : I, ∑ l : I, ∑ i : I, f i j l := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_comm]

end BMSZ.Theory.Paper.JAMS
