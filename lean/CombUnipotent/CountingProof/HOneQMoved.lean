import CombUnipotent.CountingProof.HeckeCellCharacter
import CombUnipotent.CountingProof.HOneWCell
import CombUnipotent.CountingProof.HOneQSame

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Membership after translating an index and origin. -/
theorem translated_double_iff [Fintype W] {b : W} (hb : cs.IsLongest b) (o i : W) :
    b * i ∈ Wall.double (Wall.lhs (doubleAction W)) (Wall.rhs (doubleAction W)) (simpleBasis cs hb) (b * o) ↔
      i ∈ Wall.double (Wall.lhs (doubleAction W)) (Wall.rhs (doubleAction W)) (columnBasis cs) o := by
  exact (longest_double_iff cs hb o i).symm.trans (transpose_double_iff cs hb o i)

end BMSZ.Counting.Hecke
