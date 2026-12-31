import CombUnipotent.LeviExtension.PencilBlockProjection
import CombUnipotent.LeviExtension.PencilBlockMatrix

/-! # Residual components propagate top-power range membership downwards -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ)

/-- Residual components propagate top-power range membership downwards. -/
theorem pencil_block_restrict (hz : z ≠ 0) (k : ℕ) (hk : k < n) (u : U) (h : (X ^ (k + 2)) (e u) ∈ LinearMap.range (pencilBlockMatrix X e n z)) : (X ^ k) (e u) ∈ LinearMap.range (pencilBlockMatrix X e n z) := by
  have hd : (X ^ (k + 2)) (e u) - z ^ 2 • (X ^ k) (e u) ∈
      LinearMap.range (pencilBlockMatrix X e n z) :=
    pencil_block_projection X e n z k hk u
  have hsmul : z ^ 2 • ((X ^ k) (e u)) ∈
      LinearMap.range (pencilBlockMatrix X e n z) := by
    have heq : z ^ 2 • ((X ^ k) (e u)) =
        (X ^ (k + 2)) (e u) -
          ((X ^ (k + 2)) (e u) - z ^ 2 • (X ^ k) (e u)) := by
      abel
    rw [heq]
    exact (LinearMap.range (pencilBlockMatrix X e n z)).sub_mem h hd
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  have hinv := (LinearMap.range (pencilBlockMatrix X e n z)).smul_mem
    (z ^ 2)⁻¹ hsmul
  rw [inv_smul_smul₀ hz2] at hinv
  exact hinv

end BMSZ.Theory.LeviExtension.Effective
