import CombUnipotent.JInduction.JPowerDetect
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Module BMSZ.Counting.Continuation.AV
open scoped Classical TensorProduct

variable {G H E U Z X : Type} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup X] [Module ℂ X]

/-- Two quotient classes have the same test exactly when their restrictions agree. -/
theorem power_quotient_equal (d : ℕ) (i : Z →ₗ[ℂ] Powers.space (E := E) ⊤ d) (q : Powers.space (E := E) ⊤ d →ₗ[ℂ] U) (f : U →ₗ[ℂ] Powers.space (E := E) ⊤ d) (hi : Function.Injective i) (hf : ∀ u, q (f u) = u) (D : X →ₗ[ℂ] (U →ₗ[ℂ] Z)) (x y : X) : powerColumn d i q (D x) = powerColumn d i q (D y) ↔ D x = D y := by
  exact (power_column_injective d i q f hi hf).eq_iff

end BMSZ.Counting.JInduction
