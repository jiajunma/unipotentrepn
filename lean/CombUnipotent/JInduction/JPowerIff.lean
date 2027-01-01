import CombUnipotent.JInduction.JPowerPure
import CombUnipotent.JInduction.JPowerKill
import CombUnipotent.JInduction.JPowerZero
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Module BMSZ.Counting.Continuation.AV
open scoped Classical TensorProduct

variable {G H E U Z X : Type} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup X] [Module ℂ X]

/-- Vanishing of all tests detects the zero endomorphism. -/
theorem power_read_zero_iff (d : ℕ) (A : Module.End ℂ (Powers.space (E := E) ⊤ d))  : powerRead d A = 0 ↔ A = 0 := by
  constructor
  · intro h
    exact power_read_kills_space d A (fun ν => power_read_pure_zero d A h ν)
  · intro h
    rw [h]
    exact power_read_zero d E

end BMSZ.Counting.JInduction
