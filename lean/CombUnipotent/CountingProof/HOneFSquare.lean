import CombUnipotent.CountingProof.HeckeRightType
import CombUnipotent.CountingProof.HOneFEvaluate
import CombUnipotent.CountingProof.HOneWSquare

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- The sign character has square one. -/
theorem lengthCharacter_square (g : W) : lengthCharacter cs g * lengthCharacter cs g = 1 := by
  rw [lengthCharacter_apply cs g]
  exact complexSign_square cs g

end BMSZ.Counting.Hecke
