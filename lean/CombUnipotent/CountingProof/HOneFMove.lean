import CombUnipotent.CountingProof.HeckeRightType
import CombUnipotent.CountingProof.HOneFMult
import CombUnipotent.CountingProof.HOneDTranslate

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- Moving the sign to the other component. -/
theorem sign_cell_multiplicity [Fintype W] {b : W} (hb : cs.IsLongest b) [FiniteDimensional ℂ V] (o : W) (X : Representation ℂ W V) :
    cellMultiplicity (simpleBasis cs hb) o (twist (lengthCharacter cs) X) =
      cellMultiplicity (simpleBasis cs hb) (b * o) X := by
  simpa only [longest_twice cs hb] using
    longest_cell_multiplicity cs hb (b * o) X

end BMSZ.Counting.Hecke
