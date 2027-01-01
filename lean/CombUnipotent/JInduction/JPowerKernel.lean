import CombUnipotent.JInduction.JPowerDetect
import CombUnipotent.JInduction.JPowerNull
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Module BMSZ.Counting.Continuation.AV
open scoped Classical TensorProduct

variable {G H E U Z X : Type} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup X] [Module ℂ X]

/-- The zero test detects the zero column. -/
theorem power_column_kernel (d : ℕ) (i : Z →ₗ[ℂ] Powers.space (E := E) ⊤ d) (q : Powers.space (E := E) ⊤ d →ₗ[ℂ] U) (f : U →ₗ[ℂ] Powers.space (E := E) ⊤ d) (hi : Function.Injective i) (hf : ∀ u, q (f u) = u) (T : U →ₗ[ℂ] Z) : powerColumn d i q T = 0 ↔ T = 0 := by
  constructor
  · intro h
    apply power_column_injective d i q f hi hf
    rw [h, power_column_zero]
  · intro h
    subst T
    exact power_column_zero d i q

end BMSZ.Counting.JInduction
