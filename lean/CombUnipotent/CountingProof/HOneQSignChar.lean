import CombUnipotent.CountingProof.HeckeCellCharacter
import CombUnipotent.CountingProof.HOneQRight
import CombUnipotent.CountingProof.HOneQTranslated

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Comparison with the canonical character by sign. -/
theorem longest_column_character [Fintype W] {b : W} (hb : cs.IsLongest b) (o g : W) : (rightCell (simpleBasis cs hb) (b * o)).character g = complexSign cs g * (rightCell (columnBasis cs) o).character g := by
  classical
  rw [rightCell_character (simpleBasis cs hb) (b * o) g,
    rightCell_character (columnBasis cs) o g]
  rw [← Equiv.sum_comp (Equiv.mulLeft b)
    (rightDiagonal (simpleBasis cs hb) (b * o) g)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact translated_right_diagonal cs hb o g i

end BMSZ.Counting.Hecke
