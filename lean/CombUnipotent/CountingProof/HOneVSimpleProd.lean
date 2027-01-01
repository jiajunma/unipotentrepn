import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVSimple
import CombUnipotent.CountingProof.HOnePLeft
import CombUnipotent.CountingProof.HOnePLeftUnit
import CombUnipotent.CountingProof.HOneVAct

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Identify the shifted action as simple column multiplication. -/
theorem canonical_simple_product (i : B) (f : Regular W) : product cs (canonical cs (cs.simple i)) f = shifted cs i f := by
  rw [canonical_simple cs i, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, product_simple_left cs i, one_product cs f,
    shifted_apply cs i f]

end BMSZ.Counting.Hecke
