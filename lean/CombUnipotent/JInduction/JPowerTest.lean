import CombUnipotent.JInduction.JPowerKernel
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Module BMSZ.Counting.Continuation.AV
open scoped Classical TensorProduct

variable {G H E U Z X : Type} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup X] [Module ℂ X]

/-- The test kernel on a quotient is its restriction kernel. -/
theorem power_quotient_zero (d : ℕ) (i : Z →ₗ[ℂ] Powers.space (E := E) ⊤ d) (q : Powers.space (E := E) ⊤ d →ₗ[ℂ] U) (f : U →ₗ[ℂ] Powers.space (E := E) ⊤ d) (hi : Function.Injective i) (hf : ∀ u, q (f u) = u) (D : X →ₗ[ℂ] (U →ₗ[ℂ] Z)) (x : X) : powerColumn d i q (D x) = 0 ↔ x ∈ LinearMap.ker D := by
  rw [power_column_kernel d i q f hi hf, LinearMap.mem_ker]

end BMSZ.Counting.JInduction
