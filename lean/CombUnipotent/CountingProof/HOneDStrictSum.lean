import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneDStrictAdd
import CombUnipotent.CountingProof.HOneVZero

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Summing strict Laurent powers. -/
theorem strictPowers_sum {ι : Type v} (s : Finset ι) (f : ι → Scalars) (h : ∀ z ∈ s, StrictPowers (f z)) : StrictPowers (∑ z ∈ s, f z) := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simp only [Finset.sum_empty]
      exact strictPowers_zero
  | insert a s ha ih =>
      intro h
      rw [Finset.sum_insert ha]
      apply strictPowers_add
      · exact h a (Finset.mem_insert_self a s)
      · apply ih
        intro z hz
        exact h z (Finset.mem_insert_of_mem hz)

end BMSZ.Counting.Hecke
