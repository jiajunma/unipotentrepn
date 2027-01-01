import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneVBarExpand
import CombUnipotent.CountingProof.HOneVVSum
import CombUnipotent.CountingProof.HOneVBarDiag
import CombUnipotent.CountingProof.HOneBarTriangular

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Bar reads the inverse coefficient at maximal length. -/
theorem bar_maximal {f : Regular W} {z : W} (hz : z ∈ f.support)
    (hm : ∀ x ∈ f.support, cs.length x ≤ cs.length z) :
    bar cs f z = LaurentPolynomial.invert (f z) := by
  classical
  rw [bar_expand cs f, regular_sum_entry]
  rw [Finset.sum_eq_single z]
  · simp only [Finsupp.smul_apply, smul_eq_mul, bar_diagonal, mul_one]
  · intro x hx hxz
    have hnot : ¬ BruhatLE cs z x := by
      intro hzx
      have hlt := length_lt_of_bruhat_ne cs hzx (Ne.symm hxz)
      exact (not_lt_of_ge (hm x hx)) hlt
    simp only [Finsupp.smul_apply, smul_eq_mul]
    rw [(bar_triangular cs x).2 z hnot, mul_zero]
  · intro h
    exact (h hz).elim

end BMSZ.Counting.Hecke
