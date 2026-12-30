import CombUnipotent.LeviExtension.LaurentOperatorMap

/-! # The Laurent operator with shifted grading term and constant middle term -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {Ω U : Type} [Field Ω] [AddCommGroup U] [Module Ω U]

/-- The Laurent operator with shifted grading term and constant middle term. -/
def laurentTotalOperator (A B : End Ω U) : End Ω (ℤ →₀ U) :=
  (laurentShift Ω U).comp (laurentOperatorMap A) + laurentOperatorMap B

end BMSZ.Theory.LeviExtension.Effective
