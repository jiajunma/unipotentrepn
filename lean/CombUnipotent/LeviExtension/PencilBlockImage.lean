import CombUnipotent.LeviExtension.PencilBlockSource
import CombUnipotent.LeviExtension.PencilBlockTarget
import CombUnipotent.LeviExtension.PencilBlockPair
import CombUnipotent.LeviExtension.PencilBlockMatrix

/-! # Apply the pencil-pair lemma using two explicit range witnesses -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ)

/-- Apply the pencil-pair lemma using two explicit range witnesses. -/
theorem pencil_block_image (hz : z ≠ 0) (u : U) :
    (X ^ (n + 1)) (e u) ∈ LinearMap.range (pencilBlockMatrix X e n z) ∧
      (X ^ n) (e u) ∈ LinearMap.range (pencilBlockMatrix X e n z) := by
  have hR : pencilBlockRight X e n z u =
      (X ^ (n + 1)) (e u) + z • (X ^ n) (e u) := by
    simp [pencilBlockRight]
  have hL : pencilBlockLeft X e n z u =
      (X ^ (n + 1)) (e u) - z • (X ^ n) (e u) := by
    simp [pencilBlockLeft]
  refine pencil_block_pair (X := X) (z := z) (v := e u) (n := n)
    (H := LinearMap.range (pencilBlockMatrix X e n z)) (hz := hz)
    (hp := ?_) (hm := ?_)
  · refine ⟨((u, 0), 0), ?_⟩
    rw [pencil_block_source (X := X) (e := e) (n := n) (z := z) (u := u)]
    exact hR
  · refine ⟨((0, u), 0), ?_⟩
    rw [pencil_block_target (X := X) (e := e) (n := n) (z := z) (u := u)]
    exact hL

end BMSZ.Theory.LeviExtension.Effective
