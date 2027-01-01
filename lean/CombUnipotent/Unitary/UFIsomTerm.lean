import CombUnipotent.Unitary.UFIsomModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The inner product of two scalar multiples conjugates the first coefficient. -/
theorem mixColumns_inner_term (a b : ℂ) (u w : V) :
    ⟪a • u, b • w⟫_ℂ = (conj a * b) * ⟪u, w⟫_ℂ := by
  rw [inner_smul_left (𝕜 := ℂ), inner_smul_right (𝕜 := ℂ), mul_assoc]

end BMSZ.Theory.Paper.JAMS
