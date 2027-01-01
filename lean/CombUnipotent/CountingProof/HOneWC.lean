import CombUnipotent.CountingProof.HeckeCellBasis
import CombUnipotent.CountingProof.HOneWCI

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The dual basis columns. -/
theorem simpleBasis_apply [Fintype W] {b : W} (hb : cs.IsLongest b) (i : W) : simpleBasis cs hb i = complexDual cs b i := by
  simp only [simpleBasis, coe_basisOfLinearIndependentOfCardEqFinrank']

end BMSZ.Counting.Hecke
