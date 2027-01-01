import CombUnipotent.CountingProof.HeckeCellCharacter
import CombUnipotent.CountingProof.HOneFEntry
import CombUnipotent.CountingProof.HOneQFormula

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The extended component diagonal is real. -/
theorem star_right_diagonal [Fintype W] {b : W} (hb : cs.IsLongest b) (o g i : W) : star (rightDiagonal (simpleBasis cs hb) o g i) = rightDiagonal (simpleBasis cs hb) o g i := by
  simp only [rightDiagonal_eq]
  split_ifs with h
  · simpa only using (star_simple_entry (cs := cs) (b := b) (hb := hb) (p := (1, g)) (i := i) (j := i))
  · simp only [star_zero]

end BMSZ.Counting.Hecke
