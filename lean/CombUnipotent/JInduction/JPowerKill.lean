import CombUnipotent.JInduction.JPowerSpan
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Module BMSZ.Counting.Continuation.AV
open scoped Classical TensorProduct

variable {G H E U Z X : Type} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup X] [Module ℂ X]

/-- Vanishing on powers kills the whole homogeneous space. -/
theorem power_read_kills_space (d : ℕ) (A : Module.End ℂ (Powers.space (E := E) ⊤ d)) (ha : ∀ ν, A (homogeneousInput d ν) = 0) : A = 0 := by
  apply LinearMap.ker_eq_top.mp
  apply top_unique
  rw [← homogeneous_inputs_span d E, Submodule.span_le]
  rintro _ ⟨ν, rfl⟩
  exact LinearMap.mem_ker.mpr (ha ν)

end BMSZ.Counting.JInduction
