import CombUnipotent.LeviExtension.LaurentShift

/-! # The coefficientwise action of an endomorphism on finite Laurent sums -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {Ω U : Type} [Field Ω] [AddCommGroup U] [Module Ω U]

/-- The coefficientwise action of an endomorphism on finite Laurent sums. -/
def laurentOperatorMap (L : End Ω U) : End Ω (ℤ →₀ U) :=
  Finsupp.mapRange.linearMap L

end BMSZ.Theory.LeviExtension.Effective
