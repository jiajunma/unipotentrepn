import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVBound
import CombUnipotent.CountingProof.HOneVMem

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- No correction at the unit. -/
theorem descentSet_one (cs : CoxeterSystem M W) (i : B) : descentSet cs i (1 : W) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro z hz
  have hle : cs.length z ≤ 0 := by
    simpa using descentSet_le cs i hz
  have hlt : cs.length (cs.simple i * z) < cs.length z :=
    ((mem_descentSet cs i (1 : W) z).mp hz).2
  omega

end BMSZ.Counting.Hecke
