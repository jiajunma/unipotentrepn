import CombUnipotent.CountingProof.HeckeInversion

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Convolution with a polynomial preserves strict powers. -/
theorem strictPowers_mul {p q : Scalars} (hp : StrictPowers p)
    (hq : ∀ n : ℤ, n < 0 → q.coeff n = 0) :
    StrictPowers (p * q) := by
  classical
  intro n hn
  rw [AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  split_ifs with hij
  · by_cases hi0 : i ≤ 0
    · rw [hp i hi0, zero_mul]
    · have hj0 : j < 0 := by omega
      rw [hq j hj0, mul_zero]
  · rfl

end BMSZ.Counting.Hecke
