import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Module BMSZ.Counting.Continuation.AV
open scoped Classical TensorProduct

variable {G H E U Z X : Type} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup X] [Module ℂ X]

/-- The supported column evaluates the actual included vector. -/
theorem power_column_apply (d : ℕ) (i : Z →ₗ[ℂ] Powers.space (E := E) ⊤ d) (q : Powers.space (E := E) ⊤ d →ₗ[ℂ] U) (T : U →ₗ[ℂ] Z) (ν : Module.Dual ℂ E) (x : E) :
    powerColumn d i q T ν x = (i (T (q (homogeneousInput d ν)))).val x := by
  rfl

end BMSZ.Counting.JInduction
