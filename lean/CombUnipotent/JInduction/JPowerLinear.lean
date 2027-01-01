import CombUnipotent.JInduction.JPowerAdd
import CombUnipotent.JInduction.JPowerSmul
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Module BMSZ.Counting.Continuation.AV
open scoped Classical TensorProduct

variable {G H E U Z X : Type} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup X] [Module ℂ X]

/-- The operator tests form a complex linear map. -/
theorem power_read_linear (d : ℕ) (E : Type) [AddCommGroup E] [Module ℂ E] :
    ∃ L : Module.End ℂ (Powers.space (E := E) ⊤ d) →ₗ[ℂ] (Module.Dual ℂ E → E → ℂ), ∀ A, L A = powerRead d A := by
  refine ⟨{ toFun := powerRead d, map_add' := ?_, map_smul' := ?_ }, fun A => rfl⟩
  · intro A B
    exact power_read_add d A B
  · intro c A
    exact power_read_smul d A c

end BMSZ.Counting.JInduction
