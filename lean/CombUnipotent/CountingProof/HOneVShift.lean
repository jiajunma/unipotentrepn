import CombUnipotent.CountingProof.HeckeColumn

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Moving a Laurent coefficient by a monomial. -/
theorem monomial_coeff (m n : ℤ) (p : Scalars) : ((LaurentPolynomial.T m : Scalars) * p).coeff n = p.coeff (n - m) := by
  change (AddMonoidAlgebra.single m (1 : ℤ) * p).coeff n = p.coeff (n - m)
  rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  rw [show -m + n = n - m by ring]

end BMSZ.Counting.Hecke
