import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneDBack
import CombUnipotent.CountingProof.HOneDInv
import CombUnipotent.CountingProof.HOneVInvEntry

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Change from right to left translation in the sum. -/
theorem signed_reindex [Fintype W] {b : W} (hb : cs.IsLongest b) (y t : W) : signedPair cs b (canonical cs y⁻¹) (canonical cs t⁻¹) = ∑ z : W, lengthSign cs z * canonical cs y (b * z) * canonical cs t z := by
  classical
  unfold signedPair
  rw [← Equiv.sum_comp (Equiv.inv W)
    (fun z : W => lengthSign cs z * canonical cs y⁻¹ (z * b) * canonical cs t⁻¹ z)]
  change (∑ z : W, lengthSign cs (z⁻¹) * canonical cs (y⁻¹) (z⁻¹ * b) *
    canonical cs (t⁻¹) (z⁻¹)) = _
  apply Finset.sum_congr rfl
  intro z _
  rw [lengthSign_inv cs z, inverse_translated_entry cs hb y z,
    canonical_inverse_entry cs t z]

end BMSZ.Counting.Hecke
