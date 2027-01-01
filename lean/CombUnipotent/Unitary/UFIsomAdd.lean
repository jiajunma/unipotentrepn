import CombUnipotent.Unitary.UFIsomModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Mixing distributes over addition of columns. -/
theorem mixColumns_add (M : Matrix I I ℂ) (x y : I → V) (i : I) :
    mixColumns M (fun j => x j + y j) i = mixColumns M x i + mixColumns M y i := by
  simp only [mixColumns, smul_add, Finset.sum_add_distrib]

end BMSZ.Theory.Paper.JAMS
