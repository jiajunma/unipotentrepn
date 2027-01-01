import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVLC
import CombUnipotent.CountingProof.HOneVVSum
import CombUnipotent.CountingProof.HOneVDiag
import CombUnipotent.CountingProof.HOneVSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- A maximal coefficient in the expansion. -/
theorem column_maximal {f : Regular W} {z : W} (hz : z ∈ f.support)
    (hm : ∀ x ∈ f.support, cs.length x ≤ cs.length z) :
    Finsupp.linearCombination Scalars (canonical cs) f z = f z := by
  rw [column_linearCombination, regular_sum_entry]
  rw [Finset.sum_eq_single z]
  · rw [Finsupp.smul_apply, smul_eq_mul, canonical_diagonal, mul_one]
  · intro x hx hxz
    have hnot : ¬ BruhatLE cs z x := by
      intro h
      have hlt := length_lt_of_bruhat_ne cs h (Ne.symm hxz)
      exact (not_le_of_gt hlt) (hm x hx)
    rw [Finsupp.smul_apply, smul_eq_mul, canonical_support cs x z hnot, mul_zero]
  · intro h
    exact (h hz).elim

end BMSZ.Counting.Hecke
