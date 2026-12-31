import CombUnipotent.LeviExtension.PencilBlockEvaluation
import CombUnipotent.LeviExtension.PencilBlockMatrix

/-! # Evaluation at ((0,u),0) reduces to the left block -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ)

/-- Evaluation at ((0,u),0) reduces to the left block. -/
theorem pencil_block_target (u : U) : pencilBlockMatrix X e n z ((0, u), 0) = pencilBlockLeft X e n z u := by
  simp [pencilBlockMatrix, LinearMap.coprod_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]

end BMSZ.Theory.LeviExtension.Effective
