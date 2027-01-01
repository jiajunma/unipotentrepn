import CombUnipotent.CountingProof.HeckeCellBasis
import CombUnipotent.CountingProof.HOneWRead
import CombUnipotent.CountingProof.HOneWC
import CombUnipotent.CountingProof.HOneWOther

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The coordinate functionals of the dual basis. -/
theorem simpleBasis_repr [Fintype W] {b : W} (hb : cs.IsLongest b) (f : W → ℂ) (i : W) :
    (simpleBasis cs hb).repr f i = columnDot (complexColumn cs i) f := by
  apply columnDot_repr (complexColumn cs) (simpleBasis cs hb)
  intro i j
  rw [simpleBasis_apply cs hb j]
  exact complex_pairing_rev cs hb j i

end BMSZ.Counting.Hecke
