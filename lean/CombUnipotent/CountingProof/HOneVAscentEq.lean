import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVEqual
import CombUnipotent.CountingProof.HOneVSpec
import CombUnipotent.CountingProof.HOneVBuild
import CombUnipotent.CountingProof.HOneVCorrFamily

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Identify the column at a simple ascent. -/
theorem canonical_raised (i : B) (x : W)
    (h : cs.length x < cs.length (cs.simple i * x)) :
    canonical cs (cs.simple i * x) =
      shifted cs i (canonical cs x) -
        correction cs i x (canonical cs x) (canonical cs) := by
  apply canonical_eq_of_column cs
  exact column_ascent cs i (canonical_spec cs x) h (canonical cs)
    (canonical_on_descentSet cs i x)

end BMSZ.Counting.Hecke
