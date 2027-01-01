import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVAscentEq

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Left ascent formula for the shifted action. -/
theorem canonical_ascent (i : B) (x : W) (h : cs.length x < cs.length (cs.simple i * x)) :
    shifted cs i (canonical cs x) =
      canonical cs (cs.simple i * x) + correction cs i x (canonical cs x) (canonical cs) := by
  rw [canonical_raised cs i x h, sub_add_cancel]

end BMSZ.Counting.Hecke
