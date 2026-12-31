import CombUnipotent.LeviExtension.PencilStringResidual
import CombUnipotent.LeviExtension.PencilBlockMatrix

/-! # The residual at a successor reduces to the corresponding shift -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ)

/-- The residual at a successor reduces to the corresponding shift. -/
theorem pencil_block_trace (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ)
    (w : Fin (n + 1) → V) :
    pencilStringResidual (n + 1) w = shift n w := by rfl

end BMSZ.Theory.LeviExtension.Effective
