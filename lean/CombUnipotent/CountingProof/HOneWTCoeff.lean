import CombUnipotent.CountingProof.HeckeCellBasis
import CombUnipotent.CountingProof.HOneWRead
import CombUnipotent.CountingProof.HOneWT
import CombUnipotent.CountingProof.HOneWComplex

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The coordinate functionals of the canonical basis. -/
theorem columnBasis_repr (cs : CoxeterSystem M W) [Fintype W] {b : W} (hb : cs.IsLongest b) (f : W → ℂ) (i : W) : (columnBasis cs).repr f i = columnDot (complexDual cs b i) f := by
  apply columnDot_repr (complexDual cs b) (columnBasis cs)
  intro i j
  rw [columnBasis_apply]
  exact complex_pairing cs hb j i

end BMSZ.Counting.Hecke
