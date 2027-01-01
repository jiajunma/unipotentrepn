import CombUnipotent.Unitary.UFIsomModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Mixing commutes with a common complex scalar. -/
theorem mixColumns_smul (M : Matrix I I ℂ) (c : ℂ) (x : I → V) (i : I) :
    mixColumns M (fun j => c • x j) i = c • mixColumns M x i := by
  simp only [mixColumns, Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [smul_smul, smul_smul, mul_comm]

end BMSZ.Theory.Paper.JAMS
