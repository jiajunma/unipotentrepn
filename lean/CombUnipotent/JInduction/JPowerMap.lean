import CombUnipotent.JInduction.JPowerColumn
import CombUnipotent.JInduction.JPowerEvaluation
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Module BMSZ.Counting.Continuation.AV
open scoped Classical TensorProduct

variable {G H E U Z X : Type} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup X] [Module ℂ X]

/-- Evaluation of the factored operator agrees with the column test. -/
theorem power_column_operator (d : ℕ) (i : Z →ₗ[ℂ] Powers.space (E := E) ⊤ d) (q : Powers.space (E := E) ⊤ d →ₗ[ℂ] U) (T : U →ₗ[ℂ] Z) (A : Module.End ℂ (Powers.space (E := E) ⊤ d)) (h : ∀ w, A w = i (T (q w))) : powerRead d A = powerColumn d i q T := by
  funext ν x
  rw [power_read_apply, power_column_apply, h (homogeneousInput d ν)]

end BMSZ.Counting.JInduction
