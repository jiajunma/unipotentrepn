import CombUnipotent.Unitary.UFIsomTerm
import CombUnipotent.Unitary.UFIsomModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The inner product at one output column is the double row sum. -/
theorem mixColumns_inner (M : Matrix I I ℂ) (x y : I → V) (i : I) :
    ⟪mixColumns M x i, mixColumns M y i⟫_ℂ = ∑ j : I, ∑ l : I, (conj (M j i) * M l i) * ⟪x j, y l⟫_ℂ := by
  simp only [mixColumns]
  rw [sum_inner (𝕜 := ℂ)]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_sum (𝕜 := ℂ)]
  apply Finset.sum_congr rfl
  intro l _
  exact mixColumns_inner_term (M j i) (M l i) (x j) (y l)

end BMSZ.Theory.Paper.JAMS
