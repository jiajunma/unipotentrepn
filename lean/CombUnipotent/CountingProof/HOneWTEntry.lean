import CombUnipotent.CountingProof.HeckeCellBasis
import CombUnipotent.CountingProof.HOneWTCoeff
import CombUnipotent.CountingProof.HOneWT
import CombUnipotent.CountingProof.HOneWActionOp

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Entries for canonical columns. -/
theorem column_entry [Fintype W] {b : W} (hb : cs.IsLongest b) (p : W × W) (i j : W) : regularEntry (columnBasis cs) p i j = columnDot (complexDual cs b j) (regularOperator p (complexColumn cs i)) := by
  unfold regularEntry
  rw [doubleAction_apply, columnBasis_apply, columnBasis_repr cs hb]

end BMSZ.Counting.Hecke
