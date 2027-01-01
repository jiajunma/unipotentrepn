import CombUnipotent.CountingProof.HeckeCellBasis
import CombUnipotent.CountingProof.HOneWTI

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The specialized basis columns. -/
theorem columnBasis_apply [Fintype W] (i : W) :
    columnBasis cs i = complexColumn cs i := by
  simp only [columnBasis, coe_basisOfLinearIndependentOfCardEqFinrank']

end BMSZ.Counting.Hecke
