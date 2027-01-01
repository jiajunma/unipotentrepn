import CombUnipotent.CountingProof.HeckeCellCharacter
import CombUnipotent.CountingProof.HOneQRight
import CombUnipotent.CountingProof.HOneQInverseDiag

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Inverse transpose of the two right characters. -/
theorem transpose_right_character [Fintype W] {b : W} (hb : cs.IsLongest b) (o g : W) : (rightCell (simpleBasis cs hb) o).character g = (rightCell (columnBasis cs) o).character g⁻¹ := by
  rw [rightCell_character, rightCell_character]
  exact Finset.sum_congr rfl fun i _ => transpose_right_diagonal cs hb o g i

end BMSZ.Counting.Hecke
