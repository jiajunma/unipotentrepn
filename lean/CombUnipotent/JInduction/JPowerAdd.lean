import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Module BMSZ.Counting.Continuation.AV
open scoped Classical TensorProduct

variable {G H E U Z X : Type} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup X] [Module ℂ X]

/-- Reading the two variables is additive in the operator. -/
theorem power_read_add (d : ℕ) (A : Module.End ℂ (Powers.space (E := E) ⊤ d)) (B : Module.End ℂ (Powers.space (E := E) ⊤ d)) :
    powerRead d (A + B) = powerRead d A + powerRead d B := by
  funext ν x
  rfl

end BMSZ.Counting.JInduction
