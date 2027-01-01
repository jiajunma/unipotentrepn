import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVBarStd
import CombUnipotent.CountingProof.HOneVInvStd
import CombUnipotent.CountingProof.HOneRBasis

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Inversion fixes the bar of a simple standard vector. -/
theorem invertIndex_bar_simple (i : B) : invertIndex W (bar cs (standard (cs.simple i))) = bar cs (standard (cs.simple i)) := by
  rw [bar_simple_standard cs i, map_sub, map_smul, invertIndex_simple cs i,
    invertIndex_standard, inv_one]

end BMSZ.Counting.Hecke
