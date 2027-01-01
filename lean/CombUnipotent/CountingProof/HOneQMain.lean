import CombUnipotent.CountingProof.HeckeCellCharacter
import CombUnipotent.CountingProof.HOneQSignChar
import CombUnipotent.CountingProof.HOneQInverseChar

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The right character of the translated double cell. -/
theorem longest_cell_character_inverse [Fintype W] {b : W} (hb : cs.IsLongest b) (o g : W) : (rightCell (simpleBasis cs hb) (b * o)).character g = complexSign cs g * (rightCell (simpleBasis cs hb) o).character g⁻¹ := by
  rw [longest_column_character cs hb, transpose_right_character cs hb o g⁻¹, inv_inv]

end BMSZ.Counting.Hecke
