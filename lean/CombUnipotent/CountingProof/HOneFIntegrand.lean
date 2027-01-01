import CombUnipotent.CountingProof.HeckeRightType
import CombUnipotent.CountingProof.HOneFTranslated
import CombUnipotent.CountingProof.HOneFCancel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- The two character products agree at every element. -/
theorem translated_intertwiner_term [Fintype W] {b : W} (hb : cs.IsLongest b) (o : W)
    (X : Representation ℂ W V) (g : W) [FiniteDimensional ℂ V] :
    (rightCell (simpleBasis cs hb) (b * o)).character g *
        (twist (lengthCharacter cs) X).character g⁻¹ =
      (rightCell (simpleBasis cs hb) o).character g * X.character g⁻¹ := by
  rw [translated_character_twist cs hb, char_twist]
  exact twist_scalar_cancel (lengthCharacter cs) g _ _

end BMSZ.Counting.Hecke
