import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneVMaxBar
import CombUnipotent.CountingProof.HOneVBarExpand
import CombUnipotent.CountingProof.HOneVVSum
import CombUnipotent.CountingProof.HOneBarTriangular

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Bar at a longest index. -/
theorem bar_longest {b : W} (hb : cs.IsLongest b) (f : Regular W) :
    bar cs f b = LaurentPolynomial.invert (f b) := by
  classical
  by_cases hmem : b ∈ f.support
  · exact bar_maximal cs hmem
      (fun x _ => (cs.isLongest_iff_forall_length_le (w₀ := b)).mp hb x)
  · have hfb : f b = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [bar_expand cs f, regular_sum_entry, hfb, map_zero]
    apply Finset.sum_eq_zero
    intro x hx
    have hbx : b ≠ x := by
      intro h
      subst x
      exact hmem hx
    have hnot : ¬ BruhatLE cs b x := by
      intro hle
      have hlt : cs.length b < cs.length x :=
        OAI.KLInvariance.length_lt_of_bruhat_ne cs hle hbx
      have hle' : cs.length x ≤ cs.length b :=
        (cs.isLongest_iff_forall_length_le (w₀ := b)).mp hb x
      omega
    rw [Finsupp.smul_apply, (bar_triangular cs x).2 b hnot, smul_zero]

end BMSZ.Counting.Hecke
