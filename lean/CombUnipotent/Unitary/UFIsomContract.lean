import CombUnipotent.Unitary.UFIsomDelta
import CombUnipotent.Unitary.UFIsomModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- After summing over the output index each row contributes its diagonal term. -/
theorem mixColumns_contract (M : Matrix I I ℂ) (h : M * Mᴴ = 1) (x y : I → V) (j : I) :
    (∑ l : I, ∑ i : I, (conj (M j i) * M l i) * ⟪x j, y l⟫_ℂ) = ⟪x j, y j⟫_ℂ := by
  simp_rw [← Finset.sum_mul]
  simp_rw [mixColumns_delta M h j]
  simp [ite_mul]

end BMSZ.Theory.Paper.JAMS
