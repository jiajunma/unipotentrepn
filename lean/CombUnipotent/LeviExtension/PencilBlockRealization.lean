import CombUnipotent.LeviExtension.PencilBlockEquation
import CombUnipotent.LeviExtension.PencilBlockTrace
import CombUnipotent.LeviExtension.PencilBlockConjugate
import CombUnipotent.LeviExtension.PencilBlockSingular
import CombUnipotent.LeviExtension.PencilBlockMatrix
import CombUnipotent.LeviExtension.PencilStringResidual

/-! # The pencil block realization follows by cases on n -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ)

/-- The pencil block realization follows by cases on n. -/
theorem pencil_block_realization
    (h : ∀ u, (X ^ (n + 2)) (e u) = z ^ 2 • (X ^ n) (e u))
    (a b : U) (w : Fin n → U) :
    X (pencilBlockMatrix X e n z ((a, b), w)) =
      pencilBlockMatrix X e n z ((z • a, (-z) • b), pencilStringResidual n w) := by
  cases n with
  | zero =>
      have h₀ : ∀ u, (X ^ 2) (e u) = z ^ 2 • e u := by
        intro u
        simpa using h u
      have hres : pencilStringResidual 0 w = w := by
        funext j
        exact Fin.elim0 j
      rw [hres]
      exact pencil_block_singular X e z h₀ a b w
  | succ m =>
      have h' : ∀ u, (X ^ (m + 1 + 2)) (e u) =
          z ^ 2 • (X ^ (m + 1)) (e u) := by
        simpa using h
      exact pencil_block_conjugate X e m z h' a b w

end BMSZ.Theory.LeviExtension.Effective
