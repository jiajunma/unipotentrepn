import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneVMem

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Length bound on the correction set. -/
theorem descentSet_le (cs : CoxeterSystem M W) (i : B) {x z : W} (h : z ∈ descentSet cs i x) : cs.length z ≤ cs.length x := by
  exact length_le_of_bruhat cs ((mem_descentSet cs i x z).mp h).1

end BMSZ.Counting.Hecke
