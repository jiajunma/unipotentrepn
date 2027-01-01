import CombUnipotent.CountingProof.HeckeCellCharacter
import CombUnipotent.CountingProof.HOneFDiagonal
import CombUnipotent.CountingProof.HOneQRight

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The actual right character is real. -/
theorem star_right_character [Fintype W] {b : W} (hb : cs.IsLongest b) (o g : W) :
    star ((rightCell (simpleBasis cs hb) o).character g) =
      (rightCell (simpleBasis cs hb) o).character g := by
  rw [rightCell_character, star_sum]
  exact Finset.sum_congr rfl fun i _ => star_right_diagonal cs hb o g i

end BMSZ.Counting.Hecke
