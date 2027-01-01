import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Module BMSZ.Counting.Continuation.AV
open scoped Classical TensorProduct

variable {G H E U Z X : Type} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup X] [Module ℂ X]

/-- Reading the function amounts to applying the endomorphism to the pure vector. -/
theorem power_read_apply (d : ℕ) (A : Module.End ℂ (Powers.space (E := E) ⊤ d)) (ν : Module.Dual ℂ E) (x : E) : powerRead d A ν x = (A (homogeneousInput d ν)).val x := by rfl

end BMSZ.Counting.JInduction
