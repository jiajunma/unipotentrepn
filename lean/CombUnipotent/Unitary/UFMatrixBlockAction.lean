import CombUnipotent.Unitary.UFMatrixModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Kronecker ComplexConjugate InnerProductSpace

variable {K I J : Type} [Group K] [TopologicalSpace K]

/-- The direct sum is a continuous unitary matrix action. -/
theorem matrix_action_sum [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (T : K → Matrix I I ℂ) (hT : unitaryMatrixAction T) (S : K → Matrix J J ℂ) (hS : unitaryMatrixAction S) : unitaryMatrixAction (fun k => Matrix.fromBlocks (T k) 0 0 (S k)) := by
  obtain ⟨hT1, hTmul, hTinv, hTcont⟩ := hT
  obtain ⟨hS1, hSmul, hSinv, hScont⟩ := hS
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Matrix.fromBlocks (T 1) 0 0 (S 1) = 1
    rw [hT1, hS1, Matrix.fromBlocks_one]
  · intro g h
    change Matrix.fromBlocks (T (g * h)) 0 0 (S (g * h)) =
      Matrix.fromBlocks (T g) 0 0 (S g) * Matrix.fromBlocks (T h) 0 0 (S h)
    rw [hTmul g h, hSmul g h, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
  · intro k
    change Matrix.fromBlocks (T k⁻¹) 0 0 (S k⁻¹) = (Matrix.fromBlocks (T k) 0 0 (S k))ᴴ
    rw [hTinv k, hSinv k]
    simp only [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero]
  · rintro (i | j) (k | l)
    · exact hTcont i k
    · exact continuous_const
    · exact continuous_const
    · exact hScont j l

end BMSZ.Theory.Paper.JAMS
