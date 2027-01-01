import CombUnipotent.JInduction.JPowerValue
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Module BMSZ.Counting.Continuation.AV
open scoped Classical TensorProduct

variable {G H E U Z X : Type} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup X] [Module ℂ X]

/-- Degree zero gives one even at the zero point. -/
theorem homogeneous_input_degree_zero (ν : Module.Dual ℂ E) (x : E) : (homogeneousInput 0 ν).val x = 1 := by
  rw [homogeneous_input_apply, pow_zero]

end BMSZ.Counting.JInduction
