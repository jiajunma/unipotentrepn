import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneDDiff
import CombUnipotent.CountingProof.HOneDCC
import CombUnipotent.CountingProof.HOneDDelta
import CombUnipotent.CountingProof.HOneVFixed

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Signed inversion in inverse indices. -/
theorem signed_canonical [Fintype W] {b : W} (hb : cs.IsLongest b) (y t : W) : signedPair cs b (canonical cs y) (canonical cs t) = if y = t * b then lengthSign cs t else 0 := by
  apply sub_eq_zero.mp
  apply strictPowers_fixed (signed_difference cs b y t)
  rw [map_sub, signed_canonical_fixed cs hb, signed_delta_fixed]

end BMSZ.Counting.Hecke
