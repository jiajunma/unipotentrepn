import CombUnipotent.CountingProof.HeckeRightType
import CombUnipotent.CountingProof.HOneFHom

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- The sign character on a group element. -/
theorem lengthCharacter_apply (g : W) : lengthCharacter cs g = complexSign cs g := by
  exact Classical.choose_spec (sign_hom_exists cs) g

end BMSZ.Counting.Hecke
