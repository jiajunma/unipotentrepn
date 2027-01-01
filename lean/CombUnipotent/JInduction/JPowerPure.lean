import CombUnipotent.JInduction.JPowerEvaluation
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Module BMSZ.Counting.Continuation.AV
open scoped Classical TensorProduct

variable {G H E U Z X : Type} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup X] [Module ℂ X]

/-- A vanishing bivariate test kills every pure vector. -/
theorem power_read_pure_zero (d : ℕ) (A : Module.End ℂ (Powers.space (E := E) ⊤ d)) (ha : powerRead d A = 0) (ν : Module.Dual ℂ E) : A (homogeneousInput d ν) = 0 := by
  apply Subtype.ext
  funext x
  change (A (homogeneousInput d ν)).val x = 0
  have h := congrFun (congrFun ha ν) x
  simpa only [power_read_apply, Pi.zero_apply] using h

end BMSZ.Counting.JInduction
