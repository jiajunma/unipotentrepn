import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneVVSum
import CombUnipotent.CountingProof.HOneVStd

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Standard expansion on the finite support. -/
theorem regular_expand (f : Regular W) : f = ∑ x ∈ f.support, f x • standard x := by
  classical
  apply Finsupp.ext
  intro z
  rw [regular_sum_entry]
  simp only [Finsupp.smul_apply, smul_eq_mul, standard_entry]
  by_cases hz : z ∈ f.support
  · have hsum : (∑ x ∈ f.support, f x * (if x = z then 1 else 0)) = f z := by
      rw [Finset.sum_eq_single z]
      · simp
      · intro y hy hyz
        simp [hyz]
      · exact fun h => (h hz).elim
    exact hsum.symm
  · have hfz : f z = 0 := Finsupp.notMem_support_iff.mp hz
    have hsum : (∑ x ∈ f.support, f x * (if x = z then 1 else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro y hy
      have hyz : y ≠ z := by
        intro h
        apply hz
        simpa [h] using hy
      simp [hyz]
    rw [hsum, hfz]

end BMSZ.Counting.Hecke
