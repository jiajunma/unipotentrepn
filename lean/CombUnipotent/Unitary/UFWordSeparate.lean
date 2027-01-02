import CombUnipotent.Unitary.UFWordConjugate
import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι τ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Skew symmetry isolates the scalar contribution of the first letter. -/
theorem frequency_word_separate (B : V →ₗ[ℂ] V) (v y : V) (x : ℝ) (hs : ⟪v, B y⟫_ℂ = -⟪B v, y⟫_ℂ) : ⟪v, B y⟫_ℂ = (Complex.I * (x : ℂ)) * ⟪v, y⟫_ℂ - ⟪B v - (Complex.I * (x : ℂ)) • v, y⟫_ℂ := by
  rw [hs, inner_sub_left, inner_smul_left, frequency_word_conjugate x]
  ring

end BMSZ.Theory.Paper.JAMS
