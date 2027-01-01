import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Module BMSZ.Counting.Continuation.AV
open scoped Classical TensorProduct

variable {G H E U Z X : Type} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup X] [Module ℂ X]

/-- The zero operator has zero test. -/
theorem power_read_zero (d : ℕ) (E : Type) [AddCommGroup E] [Module ℂ E] :
    powerRead d (0 : Module.End ℂ (Powers.space (E := E) ⊤ d)) = 0 := by
  funext ν x
  simp [powerRead]

end BMSZ.Counting.JInduction
