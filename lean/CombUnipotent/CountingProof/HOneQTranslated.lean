import CombUnipotent.CountingProof.HeckeCellCharacter
import CombUnipotent.CountingProof.HOneQFormula
import CombUnipotent.CountingProof.HOneQMoved
import CombUnipotent.CountingProof.HOneQDiagSign

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The sign on the full extended diagonal. -/
theorem translated_right_diagonal [Fintype W] {b : W} (hb : cs.IsLongest b) (o g i : W) :
    rightDiagonal (simpleBasis cs hb) (b * o) g (b * i) =
      complexSign cs g * rightDiagonal (columnBasis cs) o g i := by
  simp only [rightDiagonal_eq]
  rw [translated_double_iff cs hb o i]
  by_cases h : i ∈ Wall.double (Wall.lhs (doubleAction W)) (Wall.rhs (doubleAction W)) (columnBasis cs) o
  · simp only [if_pos h]
    exact translated_regular_entry cs hb g i
  · simp only [if_neg h, mul_zero]

end BMSZ.Counting.Hecke
