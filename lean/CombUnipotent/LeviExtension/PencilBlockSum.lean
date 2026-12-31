import CombUnipotent.LeviExtension.PencilBlockZero
import CombUnipotent.LeviExtension.PencilBlockAction
import CombUnipotent.LeviExtension.PencilBlockMatrix

/-! # Shifting the residual sum and cancelling its boundary terms -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ)

/-- Shifting the residual sum and cancelling its boundary terms. -/
theorem pencil_block_sum (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ)
    (h : ∀ u, (X ^ (n+1+2)) (e u) = z^2 • (X ^ (n+1)) (e u))
    (w : Fin (n+1) → U) :
    X (∑ j : Fin (n+1), pencilBlockResidual X e (n+1) z j (w j)) =
      ∑ j : Fin (n+1), pencilBlockResidual X e (n+1) z j (shift n w j) := by
  have hshift : ∀ j : Fin n, shift n w j.castSucc = w j.succ := by
    intro j
    simp [shift, j.isLt]
  have hlast : shift n w (Fin.last n) = 0 := by
    simp [shift]
  rw [map_sum, Fin.sum_univ_succ, pencil_block_zero X e n z h (w 0), zero_add]
  simp_rw [pencil_block_action X e n z]
  rw [Fin.sum_univ_castSucc]
  simp only [hshift, hlast, map_zero, add_zero]

end BMSZ.Theory.LeviExtension.Effective
