import CombUnipotent.LeviExtension.PencilBlockEvaluation
import CombUnipotent.LeviExtension.PencilBlockDiagonal
import CombUnipotent.LeviExtension.PencilBlockSum
import CombUnipotent.LeviExtension.PencilBlockMatrix

/-! # Conjugation by X respects the pencil block matrix -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ)

/-- Conjugation by X respects the pencil block matrix. -/
theorem pencil_block_conjugate
    (h : ∀ u : U, (X ^ (n + 1 + 2)) (e u) = z ^ 2 • (X ^ (n + 1)) (e u))
    (a b : U) (w : Fin (n + 1) → U) :
    X (pencilBlockMatrix X e (n + 1) z ((a, b), w)) =
      pencilBlockMatrix X e (n + 1) z ((z • a, (-z) • b), shift n w) := by
  have hev := pencil_block_evaluation X e (n + 1) z a b w
  have hev' := pencil_block_evaluation X e (n + 1) z (z • a) ((-z) • b) (shift n w)
  have hd_a := (pencil_block_diagonal X e (n + 1) z h a).1
  have hd_b := (pencil_block_diagonal X e (n + 1) z h b).2
  have hs := pencil_block_sum X e n z h w
  rw [hev, map_add, map_add, hd_a, hd_b, hs, hev']
  simp only [map_smul]

end BMSZ.Theory.LeviExtension.Effective
