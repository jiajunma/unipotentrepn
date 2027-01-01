import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneDChange
import CombUnipotent.CountingProof.HOneDRight
import CombUnipotent.CountingProof.HOneDInv
import CombUnipotent.CountingProof.HOneDTest

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The Laurent inversion identity of H11. -/
theorem canonical_inversion [Fintype W] {b : W} (hb : cs.IsLongest b) (y t : W) : (∑ z : W, lengthSign cs z * canonical cs y (b * z) * canonical cs t z) = if y = b * t then lengthSign cs t else 0 := by
  rw [← signed_reindex cs hb, signed_canonical cs hb, lengthSign_inv cs,
    inverse_longest_test cs hb]

end BMSZ.Counting.Hecke
