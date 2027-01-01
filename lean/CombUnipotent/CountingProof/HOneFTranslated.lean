import CombUnipotent.CountingProof.HeckeRightType
import CombUnipotent.CountingProof.HOneFEvaluate
import CombUnipotent.CountingProof.HOneFLongest

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- The sign twist of the original right character. -/
theorem translated_character_twist [Fintype W] {b : W} (hb : cs.IsLongest b) (o g : W) :
    (rightCell (simpleBasis cs hb) (b * o)).character g =
      lengthCharacter cs g * (rightCell (simpleBasis cs hb) o).character g := by
  rw [lengthCharacter_apply]
  exact longest_cell_character cs hb o g

end BMSZ.Counting.Hecke
