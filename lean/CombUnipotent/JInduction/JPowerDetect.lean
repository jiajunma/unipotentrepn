import CombUnipotent.JInduction.JPowerInjective
import CombUnipotent.JInduction.JPowerCancel
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Module BMSZ.Counting.Continuation.AV
open scoped Classical TensorProduct

variable {G H E U Z X : Type} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup X] [Module ℂ X]

/-- On actual homogeneous functions the bivariate tests distinguish every operator column. -/
theorem power_column_injective (d : ℕ) (i : Z →ₗ[ℂ] Powers.space (E := E) ⊤ d) (q : Powers.space (E := E) ⊤ d →ₗ[ℂ] U) (f : U →ₗ[ℂ] Powers.space (E := E) ⊤ d) (hi : Function.Injective i) (hf : ∀ u, q (f u) = u)  : Function.Injective (powerColumn d i q) := by
  intro T M h
  apply power_column_cancel d i q f hi hf T M
  apply power_read_injective d E
  simpa only [powerColumn] using h

end BMSZ.Counting.JInduction
