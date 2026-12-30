import CombUnipotent.LeviExtension.LaurentTotalOperator
import CombUnipotent.LeviExtension.LaurentSectionValue
import CombUnipotent.LeviExtension.LaurentTotalEvaluate

/-! # Evaluation also reduces subtraction of a scalar multiple -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {Ω U : Type} [Field Ω] [AddCommGroup U] [Module Ω U]

/-- Evaluation also reduces subtraction of a scalar multiple. -/
theorem laurent_total_reduction (c : Ω) (A : End Ω U) (B : End Ω U) (hc : c ≠ 0) (r : Ω) (x : ℤ →₀ U) :
    laurentSectionValue U c (laurentTotalOperator A B x - r • x) =
      (c • A (laurentSectionValue U c x) + B (laurentSectionValue U c x)) -
        r • laurentSectionValue U c x := by
  rw [map_sub, map_smul, laurent_total_evaluate c A B hc x]

end BMSZ.Theory.LeviExtension.Effective
