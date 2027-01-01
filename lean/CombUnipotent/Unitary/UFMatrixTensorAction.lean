import CombUnipotent.Unitary.UFMatrixModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Kronecker ComplexConjugate InnerProductSpace

variable {K I J : Type} [Group K] [TopologicalSpace K]

/-- The tensor action is continuous and unitary. -/
theorem matrix_action_tensor [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (T : K → Matrix I I ℂ) (hT : unitaryMatrixAction T) (S : K → Matrix J J ℂ) (hS : unitaryMatrixAction S) : unitaryMatrixAction (fun k => T k ⊗ₖ S k) := by
  rcases hT with ⟨hT1, hTmul, hTinv, hTcont⟩
  rcases hS with ⟨hS1, hSmul, hSinv, hScont⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change T 1 ⊗ₖ S 1 = 1
    rw [hT1, hS1, Matrix.one_kronecker_one]
  · intro g h
    change T (g * h) ⊗ₖ S (g * h) = (T g ⊗ₖ S g) * (T h ⊗ₖ S h)
    rw [hTmul g h, hSmul g h]
    exact Matrix.mul_kronecker_mul _ _ _ _
  · intro k
    change T k⁻¹ ⊗ₖ S k⁻¹ = (T k ⊗ₖ S k)ᴴ
    rw [hTinv k, hSinv k, Matrix.conjTranspose_kronecker]
  · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Matrix.kronecker_apply]
    exact (hTcont i₁ i₂).mul (hScont j₁ j₂)

end BMSZ.Theory.Paper.JAMS
