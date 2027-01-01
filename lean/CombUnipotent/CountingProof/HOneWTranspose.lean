import CombUnipotent.CountingProof.HeckeCellBasis
import CombUnipotent.CountingProof.HOneWCEntry
import CombUnipotent.CountingProof.HOneWTEntry
import CombUnipotent.CountingProof.HOneWDotAct
import CombUnipotent.CountingProof.HOneWSymm

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The inverse transpose for the actual matrices. -/
theorem simple_entry_transpose [Fintype W] {b : W} (hb : cs.IsLongest b) (p : W × W) (i j : W) : regularEntry (simpleBasis cs hb) p i j = regularEntry (columnBasis cs) p⁻¹ j i := by
  rw [simple_entry cs hb p i j, column_entry cs hb p⁻¹ j i]
  exact (regular_dot_adjoint p (complexColumn cs j) (complexDual cs b i)).trans
    (columnDot_comm _ _)

end BMSZ.Counting.Hecke
