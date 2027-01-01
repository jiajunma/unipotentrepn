import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneVInvEntry

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Switch the translated row under inversion. -/
theorem inverse_translated_entry {b : W} (hb : cs.IsLongest b) (y z : W) :
    canonical cs y⁻¹ (z⁻¹ * b) = canonical cs y (b * z) := by
  simpa only [mul_inv_rev, hb.inv_eq] using
    canonical_inverse_entry (cs := cs) (x := y) (z := b * z)

end BMSZ.Counting.Hecke
