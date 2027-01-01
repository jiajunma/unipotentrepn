import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneVShift

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- A positive shift has no constant or negative power. -/
theorem monomial_positive (p : Scalars) (h : ∀ k : ℤ, k < 0 → p.coeff k = 0) (n : ℤ) (hn : n ≤ 0) : ((LaurentPolynomial.T 1 : Scalars) * p).coeff n = 0 := by
  rw [monomial_coeff]
  apply h
  omega

end BMSZ.Counting.Hecke
