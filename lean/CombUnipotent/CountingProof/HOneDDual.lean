import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneDEval
import CombUnipotent.CountingProof.HOneDRing

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The dual columns of formula (I). -/
theorem dual_column_pairing [Fintype W] {b : W} (hb : cs.IsLongest b) (y u : W) : (∑ x : W, dualColumn cs b u x * atOneColumn cs y x) = if y = u then (1 : ℤ) else 0 := by
  simpa only [atOne_signed_term] using canonical_dual_map cs hb atOne y u

end BMSZ.Counting.Hecke
