import CombUnipotent.JInduction.JPowerRange
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Module BMSZ.Counting.Continuation.AV
open scoped Classical TensorProduct

variable {G H E U Z X : Type} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup X] [Module ℂ X]

/-- Pure powers span the actual homogeneous subtype in all degrees. -/
theorem homogeneous_inputs_span (d : ℕ) (E : Type) [AddCommGroup E] [Module ℂ E] : Submodule.span ℂ (Set.range (homogeneousInput d (E := E))) = (⊤ : Submodule ℂ (Powers.space (E := E) ⊤ d)) := by
  apply Submodule.map_injective_of_injective (Submodule.subtype_injective _)
  rw [Submodule.map_span, homogeneous_input_range d E,
    Submodule.map_subtype_top] <;> rfl

end BMSZ.Counting.JInduction
