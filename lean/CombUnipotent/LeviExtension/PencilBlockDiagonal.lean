import CombUnipotent.LeviExtension.PencilBlockPositive
import CombUnipotent.LeviExtension.PencilBlockNegative
import CombUnipotent.LeviExtension.PencilBlockMatrix

/-! # Evaluate the right and left pencil blocks and apply the two eigenvector identities -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ)

/-- Evaluate the right and left pencil blocks and apply the two eigenvector identities. -/
theorem pencil_block_diagonal (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ)
    (h : ∀ u, (X ^ (n + 2)) (e u) = z ^ 2 • (X ^ n) (e u)) (u : U) :
    X ((pencilBlockRight X e n z) u) = z • ((pencilBlockRight X e n z) u) ∧
      X ((pencilBlockLeft X e n z) u) = (-z) • ((pencilBlockLeft X e n z) u) := by
  have hR : (pencilBlockRight X e n z) u =
      (X ^ (n + 1)) (e u) + z • (X ^ n) (e u) := by
    simp [pencilBlockRight, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.smul_apply]
  have hL : (pencilBlockLeft X e n z) u =
      (X ^ (n + 1)) (e u) - z • (X ^ n) (e u) := by
    simp [pencilBlockLeft, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.smul_apply]
  constructor
  · rw [hR]
    exact pencil_block_positive X z (e u) (h u)
  · rw [hL]
    exact pencil_block_negative X z (e u) (h u)

end BMSZ.Theory.LeviExtension.Effective
