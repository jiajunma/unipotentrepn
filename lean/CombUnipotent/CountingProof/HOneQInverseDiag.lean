import CombUnipotent.CountingProof.HeckeCellCharacter
import CombUnipotent.CountingProof.HOneQFormula
import CombUnipotent.CountingProof.HOneQSame
import CombUnipotent.CountingProof.HOneWTranspose

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Diagonal entries for inverse right elements. -/
theorem transpose_right_diagonal [Fintype W] {b : W} (hb : cs.IsLongest b) (o g i : W) :
    rightDiagonal (simpleBasis cs hb) o g i =
      rightDiagonal (columnBasis cs) o g⁻¹ i := by
  rw [rightDiagonal_eq (simpleBasis cs hb) o g i,
    rightDiagonal_eq (columnBasis cs) o (g⁻¹) i]
  rw [transpose_double_iff cs hb o i]
  rw [simple_entry_transpose cs hb (1, g) i i]
  simp

end BMSZ.Counting.Hecke
