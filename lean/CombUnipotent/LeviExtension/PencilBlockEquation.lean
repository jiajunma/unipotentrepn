import CombUnipotent.LeviExtension.PencilStringResidual
import CombUnipotent.LeviExtension.PencilBlockMatrix

/-! # The zero residual agrees with every empty family -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ)

/-- The zero residual agrees with every empty family. -/
theorem pencil_block_equation (w : Fin 0 → V) : (pencilStringResidual 0) w = w := by
  rw [show pencilStringResidual 0 = (0 : End ℂ (Fin 0 → V)) from rfl, LinearMap.zero_apply]
  funext i
  exact Fin.elim0 i

end BMSZ.Theory.LeviExtension.Effective
