import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneDStrictSum
import CombUnipotent.CountingProof.HOneDRemove

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Only the simultaneous diagonal can contribute a constant. -/
theorem signed_difference [Fintype W] (b y t : W) :
    StrictPowers (signedPair cs b (canonical cs y) (canonical cs t) -
      (if y = t * b then lengthSign cs t else 0)) := by
  have h := strictPowers_sum (Finset.univ : Finset W)
    (fun z => lengthSign cs z * canonical cs y (z * b) * canonical cs t z -
      (if z = t then (if y = t * b then lengthSign cs t else 0) else 0))
    (fun z _ => signed_remove cs b y t z)
  rw [Finset.sum_sub_distrib] at h
  have hs : (∑ z ∈ (Finset.univ : Finset W),
      (if z = t then (if y = t * b then lengthSign cs t else 0) else 0)) =
      (if y = t * b then lengthSign cs t else 0) := by
    simp
  rw [hs] at h
  exact h

end BMSZ.Counting.Hecke
