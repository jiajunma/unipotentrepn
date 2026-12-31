import CombUnipotent.LeviExtension.CayleyPathDifference

/-! # The symmetric sum of two rank-one operators for the alternating form -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] (Q : ClassicalSpace V)

/-- The symmetric sum of two rank-one operators for the alternating form. -/
def pencilDyad (u v : V) : End ℂ V :=
  (Q.B v).smulRight u + (Q.B u).smulRight v

end BMSZ.Theory.LeviExtension.Effective
