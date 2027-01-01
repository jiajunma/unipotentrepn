import CombUnipotent.CountingProof.HeckeCellBasis
import CombUnipotent.CountingProof.HOneWCEntry
import CombUnipotent.CountingProof.HOneWTEntry
import CombUnipotent.CountingProof.HOneWTerm

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The signed change of regular matrices. -/
theorem simple_entry_twist [Fintype W] {b : W} (hb : cs.IsLongest b) (p : W × W) (i j : W) : regularEntry (simpleBasis cs hb) p i j = (complexSign cs i * complexSign cs j * complexSign cs p.1 * complexSign cs p.2) * regularEntry (columnBasis cs) (changeLeft b p) (b * i) (b * j) := by
  rw [simple_entry cs hb, column_entry cs hb]
  unfold columnDot
  rw [← Equiv.sum_comp (Equiv.mulLeft b)
    (fun x : W => complexDual cs b (b * j) x *
      regularOperator (changeLeft b p) (complexColumn cs (b * i)) x),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  exact signed_entry_term cs hb p i j x

end BMSZ.Counting.Hecke
