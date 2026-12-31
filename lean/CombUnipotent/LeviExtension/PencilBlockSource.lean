import CombUnipotent.LeviExtension.PencilBlockEvaluation
import CombUnipotent.LeviExtension.PencilBlockMatrix

/-! # The matrix block on a right-block-only source evaluates to the right block -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ)

/-- The matrix block on a right-block-only source evaluates to the right block. -/
theorem pencil_block_source (u : U) :
    pencilBlockMatrix X e n z ((u, 0), 0) = pencilBlockRight X e n z u := by
  simp [pencilBlockMatrix, LinearMap.coprod_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]

end BMSZ.Theory.LeviExtension.Effective
