import CombUnipotent.LeviExtension.PencilBlockEntry
import CombUnipotent.LeviExtension.PencilBlockMatrix

/-! # Project the required residual entry using its reversal index -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ)

/-- Project the required residual entry using its reversal index. -/
theorem pencil_block_projection (k : ℕ) (hk : k < n) (u : U) : (X ^ (k+2)) (e u) - z^2 • (X ^ k) (e u) ∈ LinearMap.range (pencilBlockMatrix X e n z) := by
  have hmem : pencilBlockResidual X e n z (Fin.rev (⟨k, hk⟩ : Fin n)) u ∈
      LinearMap.range (pencilBlockMatrix X e n z) := by
    rw [← pencil_block_entry X e n z (Fin.rev (⟨k, hk⟩ : Fin n)) u]
    exact LinearMap.mem_range_self _ _
  simpa [pencilBlockResidual, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.smul_apply] using hmem

end BMSZ.Theory.LeviExtension.Effective
