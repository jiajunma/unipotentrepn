import CombUnipotent.CountingProof.HeckeCellBasis
import CombUnipotent.CountingProof.HOneWCCoeff
import CombUnipotent.CountingProof.HOneWC
import CombUnipotent.CountingProof.HOneWActionOp

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Entries for the signed dual columns. -/
theorem simple_entry (cs : CoxeterSystem M W) [Fintype W] {b : W} (hb : cs.IsLongest b) (p : W × W) (i j : W) :
    regularEntry (simpleBasis cs hb) p i j =
      columnDot (complexColumn cs j) (regularOperator p (complexDual cs b i)) := by
  rw [regularEntry, simpleBasis_repr cs hb, doubleAction_apply, simpleBasis_apply cs hb]

end BMSZ.Counting.Hecke
