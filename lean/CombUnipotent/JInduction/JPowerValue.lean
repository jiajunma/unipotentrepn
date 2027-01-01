import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Module BMSZ.Counting.Continuation.AV
open scoped Classical TensorProduct

variable {G H E U Z X : Type} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup X] [Module ℂ X]

/-- The pure vector evaluates to the pointwise power. -/
theorem homogeneous_input_apply (d : ℕ) (ν : Module.Dual ℂ E) (x : E) :
    (homogeneousInput d ν).val x = (ν x) ^ d := by
  rfl

end BMSZ.Counting.JInduction
