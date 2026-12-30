import CombUnipotent.LeviExtension.LaurentOperatorMap
import CombUnipotent.LeviExtension.LaurentSectionValue

/-! # Coefficientwise maps commute with evaluation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {Ω U : Type} [Field Ω] [AddCommGroup U] [Module Ω U]

/-- Coefficientwise maps commute with evaluation. -/
theorem laurent_operator_value (c : Ω) (L : End Ω U) (x : ℤ →₀ U) :
    laurentSectionValue U c (laurentOperatorMap L x) = L (laurentSectionValue U c x) := by
  refine Finsupp.induction_linear x (by simp) (fun f g hf hg => ?_) (fun i u => ?_)
  · simp only [map_add, hf, hg]
  · simp [laurentSectionValue, laurentOperatorMap, Finsupp.lsum_single,
      Finsupp.mapRange_single]

end BMSZ.Theory.LeviExtension.Effective
