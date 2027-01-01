import CombUnipotent.CountingProof.HeckeCellCharacter
import CombUnipotent.CountingProof.HOneFInverse
import CombUnipotent.CountingProof.HOneQMain

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The character on the translated double cell. -/
theorem longest_cell_character [Fintype W] {b : W} (hb : cs.IsLongest b) (o g : W) : (rightCell (simpleBasis cs hb) (b * o)).character g = complexSign cs g * (rightCell (simpleBasis cs hb) o).character g := by
  rw [longest_cell_character_inverse cs hb o g, simple_character_inverse cs hb o g]

end BMSZ.Counting.Hecke
