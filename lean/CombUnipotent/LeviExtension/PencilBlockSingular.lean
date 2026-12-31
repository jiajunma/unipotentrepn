import CombUnipotent.LeviExtension.PencilBlockEvaluation
import CombUnipotent.LeviExtension.PencilBlockDiagonal
import CombUnipotent.LeviExtension.PencilBlockMatrix

/-! # At n = 0 the pencil block has the stated diagonal action -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ)

/-- At n = 0 the pencil block has the stated diagonal action. -/
theorem pencil_block_singular (X : End ℂ V) (e : U →ₗ[ℂ] V) (z : ℂ)
    (h : ∀ (u : U), (X ^ 2) (e u) = z ^ 2 • e u) (a b : U) (w : Fin 0 → U) :
    X (pencilBlockMatrix X e 0 z ((a, b), w)) =
      pencilBlockMatrix X e 0 z ((z • a, (-z) • b), w) := by
  have h₀ : ∀ u : U, (X ^ (0 + 2)) (e u) = z ^ 2 • (X ^ 0) (e u) := by
    intro u
    simpa using h u
  have hdiagA := pencil_block_diagonal X e 0 z h₀ a
  have hdiagB := pencil_block_diagonal X e 0 z h₀ b
  have hF :
      pencilBlockMatrix X e 0 z ((a, b), w) =
        pencilBlockRight X e 0 z a + pencilBlockLeft X e 0 z b := by
    simpa using pencil_block_evaluation X e 0 z a b w
  have hF' :
      pencilBlockMatrix X e 0 z ((z • a, (-z) • b), w) =
        pencilBlockRight X e 0 z (z • a) +
          pencilBlockLeft X e 0 z ((-z) • b) := by
    simpa using pencil_block_evaluation X e 0 z (z • a) ((-z) • b) w
  rw [hF, hF', map_add, hdiagA.1, hdiagB.2]
  rw [map_smul, map_smul]

end BMSZ.Theory.LeviExtension.Effective
