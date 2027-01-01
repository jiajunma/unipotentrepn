import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneDOne
import CombUnipotent.CountingProof.HOneVStd

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Pairing with the unit reads the top coefficient. -/
theorem signedPair_unit [Fintype W] (b : W) (f : Regular W) : signedPair cs b f (standard 1) = f b := by
  classical
  unfold signedPair
  rw [Finset.sum_eq_single (1 : W)]
  · simp [lengthSign_one cs, standard_entry]
  · intro z _ hz
    rw [standard_entry, if_neg (Ne.symm hz), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ (1 : W)) h

end BMSZ.Counting.Hecke
