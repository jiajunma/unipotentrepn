import CombUnipotent.LeviExtension.LaurentTotalOperator
import CombUnipotent.LeviExtension.LaurentOperatorValue
import CombUnipotent.LeviExtension.LaurentShiftValue

/-! # The total operator evaluates to c times A plus B -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {Ω U : Type} [Field Ω] [AddCommGroup U] [Module Ω U]

/-- The total operator evaluates to c times A plus B. -/
theorem laurent_total_evaluate (c : Ω) (A : End Ω U) (B : End Ω U) (hc : c ≠ 0) (x : ℤ →₀ U) :
    laurentSectionValue U c (laurentTotalOperator A B x) =
      c • A (laurentSectionValue U c x) + B (laurentSectionValue U c x) := by
  simp only [laurentTotalOperator, LinearMap.add_apply, LinearMap.comp_apply, map_add]
  rw [laurent_shift_value c hc, laurent_operator_value, laurent_operator_value]

end BMSZ.Theory.LeviExtension.Effective
