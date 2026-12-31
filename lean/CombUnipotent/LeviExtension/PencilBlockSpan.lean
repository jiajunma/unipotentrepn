import CombUnipotent.LeviExtension.PencilBlockClosed
import CombUnipotent.LeviExtension.PencilBlockLimit
import CombUnipotent.LeviExtension.PencilBlockMatrix

/-! # The matrix range satisfies the cyclic spanning criterion -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ)

/-- The matrix range satisfies the cyclic spanning criterion. -/
theorem pencil_block_span (hz : z ≠ 0) (h : ∀ u, (X ^ (n + 2)) (e u) = z ^ 2 • (X ^ n) (e u)) (hg : ∀ J : Submodule ℂ V, (∀ x ∈ J, X x ∈ J) → (∀ u, e u ∈ J) → J = ⊤) : Function.Surjective (pencilBlockMatrix X e n z) := by
  have htop : LinearMap.range (pencilBlockMatrix X e n z) = ⊤ := by
    apply pencil_block_closed (X := X) (e := e)
    · intro u k
      exact pencil_block_limit (X := X) (e := e) (n := n) (z := z) hz u (h u) k
    · exact hg
  exact LinearMap.range_eq_top.mp htop

end BMSZ.Theory.LeviExtension.Effective
