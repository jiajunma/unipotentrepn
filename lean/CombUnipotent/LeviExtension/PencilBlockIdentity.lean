import CombUnipotent.LeviExtension.PencilBlockEvaluation
import CombUnipotent.LeviExtension.PencilBlockSwap
import CombUnipotent.LeviExtension.PencilBlockGrading
import CombUnipotent.LeviExtension.PencilBlockMatrix

/-! # The pencil matrix intertwines S with the indicated swap on its inputs -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ)
    (S : End ℂ V) (D : End ℂ U)

/-- The pencil matrix intertwines S with the indicated swap on its inputs. -/
theorem pencil_block_identity
    (hx : ∀ v : V, S (X v) = - X (S v))
    (he : ∀ u : U, S (e u) = ((-1 : ℂ) ^ (n + 1)) • e (D u))
    (a : U) (b : U) (w : Fin n → U) :
    S (pencilBlockMatrix X e n z ((a, b), w)) =
      pencilBlockMatrix X e n z
        ((D b, D a), fun j : Fin n => ((-1 : ℂ) ^ j.val) • D (w j)) := by
  rw [pencil_block_evaluation X e n z a b w,
    pencil_block_evaluation X e n z (D b) (D a)
      (fun j : Fin n => ((-1 : ℂ) ^ j.val) • D (w j))]
  simp only [map_add, map_sum]
  rw [(pencil_block_swap X e n z S D hx he a).1,
    (pencil_block_swap X e n z S D hx he b).2]
  simp_rw [pencil_block_grading X e n z S D hx he]
  rw [add_comm (pencilBlockLeft X e n z (D a))
    (pencilBlockRight X e n z (D b))]

end BMSZ.Theory.LeviExtension.Effective
