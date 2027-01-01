import CombUnipotent.JInduction.JPowerColumn
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Module BMSZ.Counting.Continuation.AV
open scoped Classical TensorProduct

variable {G H E U Z X : Type} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup X] [Module ℂ X]

/-- The zero column has zero polynomial test. -/
theorem power_column_zero (d : ℕ) (i : Z →ₗ[ℂ] Powers.space (E := E) ⊤ d) (q : Powers.space (E := E) ⊤ d →ₗ[ℂ] U) : powerColumn d i q (0 : U →ₗ[ℂ] Z) = 0 := by
  funext ν x
  rw [power_column_apply]
  simp

end BMSZ.Counting.JInduction
